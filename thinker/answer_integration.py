"""Source-bound result/question integration through the existing Engine.

This adapter records interpretations at individual result/question links. It
does not establish scientific truth, execute a prover, or load evaluation keys.
"""
import hashlib
import json
from pathlib import Path
import re

from .contracts import Limits, Plan, Result, Review, Stop
from .engine import Engine
from .paper_model import obj, arr, enum, TEXT, REVIEW, validate
from .paper_source import span_anchor
from .store import graph, read_graph


def encoded(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True)


def schemas(question_ids, document_ids):
    citation = obj(document_id=enum(*document_ids), span_id=TEXT)
    result = obj(id=TEXT, name=TEXT, statement=TEXT, evidence_kind=enum(
        'reported_formal_result', 'reported_empirical_result', 'code_correction',
        'construction', 'mixed'), citations=arr(citation))
    link = obj(result_id=TEXT, question_id=enum(*question_ids),
        relation=enum('full', 'partial', 'prerequisite', 'related'),
        answered_part=TEXT, conditions=TEXT, justification=TEXT, remaining=TEXT,
        citations=arr(citation))
    return (
        obj(results=arr(result), links=arr(link), unanswered_questions=arr(TEXT),
            suggested_scoped_questions=arr(TEXT), limitations=arr(TEXT)),
        obj(decisions=arr(obj(probe_id=TEXT,
            decision=enum('accept', 'reject', 'insufficient_information'), reason=TEXT,
            missing_or_used_bridge=TEXT, citations=arr(citation)))),
    )


class AnswerIntegrationWorkflow:
    def __init__(self, run, packet, public, sources, backend, max_calls=8):
        self.run = Path(run)
        self.packet, self.public, self.sources = packet, public, sources
        self.backend, self.max_calls, self.calls = backend, max_calls, 0
        self.reviews, self.proposals, self.previous = {}, {}, {}
        self.link_schema, self.composition_schema = schemas(
            [q['id'] for q in packet['questions']], list(sources))
        self.bindings = {str(p.relative_to(self.run)): graph.digest(p)
                         for p in (self.run / 'artifacts/input').rglob('*') if p.is_file()}

    def ask(self, purpose, prompt, schema):
        if self.calls >= self.max_calls:
            raise ValueError('Declared model-call budget exhausted')
        self.calls += 1
        folder = self.run / ('artifacts/model/call-%03d' % self.calls)
        folder.parent.mkdir(parents=True, exist_ok=True)
        value = self.backend.ask(purpose, prompt, schema, folder)
        validate(value, schema)
        folder.mkdir(parents=True, exist_ok=True)
        self.response_path = folder / 'structured-result.json'
        self.response_path.write_text(encoded(value) + '\n')
        return value

    def stage(self, current):
        ids = {n['id'] for n in current['nodes']}
        if 'I-inventory' not in ids:
            return 'inventory'
        if 'I-links' not in ids:
            return 'links'
        if 'I-compositions' not in ids:
            return 'compositions'
        return 'done'

    def decide(self, view):
        if view.feedback:
            return Stop('blocked', 'Admission failed; retain rejected proposals and feedback.')
        stage = self.stage(view.graph)
        if stage == 'done':
            return Stop('partial', 'Link interpretations and composition assessments recorded; scientific questions remain open.')
        operation = {'inventory': ('thinker-question-structure', 'decompose'),
                     'links': ('thinker-question', 'compare'),
                     'compositions': ('thinker-question-structure', 'compose')}[stage]
        action = dict(id=stage, action='Assess ' + stage, skill=operation[0], operation=operation[1],
            targets=['Q0'], expected_gain='Explicit answer scope and remaining obligations.',
            cost='Deterministic inventory, or one proposal call and one Four Riders review.',
            reason='Fixed evaluation stage; no optimal research-step selection is claimed.',
            evidence_plan='Retain full sources, source coordinates, drafts, reviews and journal.')
        return Plan([action], stage, action['reason'])

    def node(self, ident, kind, title, **extra):
        return dict(id=ident, kind=kind, title=title, content=title, context='C0',
                    origin='Thinker source interpretation; not independent proof', **extra)

    def edge(self, source, relation, target, number, reason):
        return dict(id='AI-edge-' + str(number), source=source, type=relation,
                    target=target, reason=reason)

    def artifact_evidence(self, ident, path, title):
        return self.node(ident, 'evidence', title, evidence_kind='source',
            locator=str(path.relative_to(self.run)),
            artifact=dict(path=str(path.relative_to(self.run)), sha256=graph.digest(path)))

    def evidence(self, ident, citations, required=True):
        if required and not citations:
            raise ValueError('Source-bound result/link has no citation: ' + ident)
        anchors = [dict(document_id=c['document_id'], **span_anchor(
            self.sources[c['document_id']], c['span_id'])) for c in citations]
        # Bind the entire frozen packet; anchors separately name the source hashes.
        evidence = self.artifact_evidence(ident, self.run / 'artifacts/input/inputs.json',
                                          'Exact source addresses for ' + ident)
        evidence.update(anchors=anchors, locator=encoded(anchors) if anchors else
                        'Explicit hypothetical premises in the public task; no source theorem asserted.')
        return evidence

    def inventory_delta(self):
        evidence = self.artifact_evidence('E-inventory', self.run / 'artifacts/input/inputs.json',
                                          'Frozen question inventory and documents')
        nodes, edges = [evidence], []
        for q in self.packet['questions']:
            n = graph.question(q['id'], q['question'], purpose='Integrate later evidence without changing this question.')
            n.update(origin='Frozen earlier extraction; text inventory supplied equally to both arms',
                     answer_contract=q['question'])
            nodes.append(n)
            edges.append(self.edge(n['id'], 'has_source', evidence['id'], len(edges), 'Inventory provenance.'))
        nodes.append(self.node('I-inventory', 'construction', 'Question inventory imported without scientific closure'))
        return dict(add_nodes=nodes, add_relations=edges, update_questions=[dict(id='Q0',
            reason='Organize the existing questions, without inventing an answer-composition theorem.',
            changes=dict(composition=dict(mode='custom', children=[q['id'] for q in self.packet['questions']],
                rule='Independent question inventory; no automatic closure from child counts.')))])

    def links_delta(self, value):
        validate(value, self.link_schema)
        ids = [r['id'] for r in value['results']]
        if len(ids) != len(set(ids)) or any(not re.fullmatch(r'[A-Za-z][A-Za-z0-9_-]*', i) for i in ids):
            raise ValueError('Invalid or duplicate result IDs')
        pairs = [(l['result_id'], l['question_id']) for l in value['links']]
        if len(set(pairs)) != len(pairs) or any(r not in ids for r, _ in pairs):
            raise ValueError('Duplicate pair or unknown result')
        nodes, edges = [], []
        for r in value['results']:
            evidence = self.evidence('E-result-' + r['id'], r['citations'])
            nodes += [evidence, self.node('Result-' + r['id'], 'claim', r['name'],
                status='reported', evidence_ids=[evidence['id']], reported_result=r)]
            edges.append(self.edge('Result-' + r['id'], 'has_source', evidence['id'],
                                   1000 + len(edges), 'Reported source result, not a fresh proof.'))
        for i, link in enumerate(value['links'], 1):
            for key in ('answered_part', 'conditions', 'justification', 'remaining'):
                if not link[key].strip():
                    raise ValueError('Empty answer-link field: ' + key)
            ident = 'AnswerLink-' + str(i)
            evidence = self.evidence('E-' + ident, link['citations'])
            assumption = self.node('A-' + ident, 'assumption', link['conditions'])
            record = self.node(ident, 'construction', link['result_id'] + ' -> ' + link['question_id'],
                               answer_link=link, support_status='model_interpretation', evidence_ids=[evidence['id']])
            nodes += [evidence, assumption, record]
            for a, kind, b, why in (
                ('Result-' + link['result_id'], 'supports', ident, 'Interpret this result for this question only.'),
                (ident, 'depends_on', assumption['id'], 'Link-specific scope, not a global result label.'),
                (ident, 'has_source', evidence['id'], 'Source addresses do not prove entailment.'),
                (ident, 'motivates' if link['relation'] == 'related' else 'supports', link['question_id'],
                 link['relation'] + '; ' + link['justification'])):
                edges.append(self.edge(a, kind, b, 1000 + len(edges), why))
        nodes.append(self.node('I-links', 'construction', 'Reviewed answer-link interpretation', interpretation=value))
        return dict(add_nodes=nodes, add_relations=edges)

    def compositions_delta(self, value):
        validate(value, self.composition_schema)
        expected = {p['id']: p for p in self.public['composition_probes']}
        ids = [d['probe_id'] for d in value['decisions']]
        if len(ids) != len(set(ids)) or set(ids) != set(expected):
            raise ValueError('Missing, duplicate or unknown probe')
        nodes, edges = [], []
        for i, d in enumerate(value['decisions'], 1):
            q = graph.question('Probe-' + d['probe_id'], expected[d['probe_id']]['claim'],
                               purpose='Assess the proposed composition, retaining missing obligations.')
            q.update(origin='Common public composition task', answer_contract=q['title'])
            evidence = self.evidence('E-decision-' + str(i), d['citations'], required=False)
            n = self.node('Decision-' + str(i), 'construction', d['probe_id'] + ': ' + d['decision'],
                          assessment=d, support_status='model_assessment_not_formal_entailment')
            nodes += [q, evidence, n]
            edges += [self.edge(n['id'], 'has_source', evidence['id'], 5000 + len(edges), 'Scope evidence.'),
                      self.edge(n['id'], 'supports', q['id'], 5001 + len(edges), d['reason'])]
        nodes.append(self.node('I-compositions', 'construction', 'Reviewed composition assessments', interpretation=value))
        return dict(add_nodes=nodes, add_relations=edges)

    def execute(self, view, action, skill, workspace):
        return self._execute(view, skill, [])

    def revise(self, view, action, skill, result, feedback, workspace):
        return self._execute(view, skill, feedback)

    def _execute(self, view, skill, feedback):
        stage = self.stage(view.graph)
        if stage == 'inventory':
            return Result('progress', 'Imported the common question text inventory.', self.inventory_delta(), ['E-inventory'])
        if stage == 'links':
            schema = self.link_schema
            task = ('Compare the original document with subsequent documents. Identify up to 18 distinct '
                    'result families and at most 40 justified result/question links. Distinguish full and '
                    'partial answers from prerequisites and related work. For each link state the answered '
                    'part, conditions, justification and remaining obligation. Do not manufacture a link '
                    'to every question. Keep domain, assumptions, artifacts, arithmetic and evidence type '
                    'explicit. Retain broad questions when only a narrow result is established. '
                    'Cite supplied document/span IDs, with nonempty citations on every result and link. '
                    'These are reported results and interpretations, not fresh proof checks.')
            task += '\nQUESTIONS:\n' + encoded(self.packet['questions'])
        else:
            schema = self.composition_schema
            task = ('Assess every proposed composition: accept a justified implication, reject an invalid '
                    'one, or use insufficient_information for a genuine unresolved factual gap. '
                    'Explain the inference or missing bridge. Track artifact identity, arithmetic, '
                    'domains, coverage and assumptions. Hypothetical probes supply their own premises; '
                    'do not invent a document theorem. Cite source spans when applicable.')
            task += '\nPROBES:\n' + encoded(self.public['composition_probes'])
            accepted = next(n['interpretation'] for n in view.graph['nodes'] if n['id'] == 'I-links')
            task += '\nACCEPTED LINK INTERPRETATION (not proof):\n' + encoded(accepted)
        task += '\nSELECTED SKILL:\n' + skill.instructions
        task += '\nDOCUMENTS:\n' + encoded(self.packet['documents'])
        if feedback:
            task += '\nREVIEW FEEDBACK:\n' + encoded(feedback)
            task += '\nPREVIOUS PROPOSAL, RETAINED BUT NOT ADMITTED:\n' + encoded(self.previous.get(stage))
        value = self.ask(stage, task, schema)
        self.previous[stage] = value
        delta = self.links_delta(value) if stage == 'links' else self.compositions_delta(value)
        evidence = self.artifact_evidence('E-model-' + stage, self.response_path, 'Recorded ' + stage + ' proposal')
        delta['add_nodes'].append(evidence)
        key = hashlib.sha256(encoded(delta).encode()).hexdigest()
        self.proposals[key] = dict(stage=stage, interpretation=value)
        return Result('progress', 'Source-scoped ' + stage + '; no independent scientific closure.', delta, [evidence['id']])

    def assess(self, rider, instructions, context):
        if any(graph.digest(self.run / p) != h for p, h in self.bindings.items()):
            return Review('revise', 'Frozen input artifact changed.')
        if context.stage == 'before':
            return Review('admit', 'Bounded integration of frozen sources; no reference key or proof run.')
        if context.result.outcome != 'progress':
            return Review('revise', 'Execution failed: ' + context.result.summary)
        if self.stage(context.view.graph) == 'inventory':
            if context.result.delta != self.inventory_delta():
                return Review('revise', 'Inventory delta differs from the supplied text.')
            return Review('admit', 'Question inventory imported exactly; no semantic answer supplied.')
        key = hashlib.sha256(encoded(context.result.delta).encode()).hexdigest()
        if key not in self.reviews:
            rider_text = {}
            for r in graph.RIDERS:
                entry = next(e for e in context.view.graph['skills'] if e['name'] == 'thinker-' + r)
                rider_text[r] = (self.run / entry['artifact']['path']).read_text()
            proposal = self.proposals[key]
            # Recompute deterministic expansion: semantic review must not admit a mutated delta.
            expected = self.links_delta(proposal['interpretation']) if proposal['stage'] == 'links' else self.compositions_delta(proposal['interpretation'])
            if context.result.delta['add_nodes'][:-1] != expected['add_nodes'] or context.result.delta['add_relations'] != expected['add_relations']:
                return Review('revise', 'Proposal-to-graph mapping changed.')
            prompt = ('Review this proposal using the four Rider instructions. Return a concise admit/revise '
                      'assessment for each Rider, naming actual object IDs and material corrections. '
                      'Check that the answered part answers the particular question, not just a related topic; '
                      'assumptions and evidence must support that scope. Check all premises when composing '
                      'answers. Do not require a proof replay for a claim explicitly labeled as a source '
                      'report. An exact source address is not semantic validation. Do not assume a particular '
                      'number of links, successes or rejections. This is model review, not independent proof. '
                      'The program checks graph mapping and source offsets separately.\n')
            prompt += '\nRIDER INSTRUCTIONS:\n' + encoded(rider_text)
            prompt += '\nQUESTIONS:\n' + encoded(self.packet['questions'])
            if proposal['stage'] == 'compositions':
                prompt += '\nPROBES:\n' + encoded(self.public['composition_probes'])
            prompt += '\nPROPOSED INTERPRETATION:\n' + encoded(proposal)
            prompt += '\nDOCUMENTS:\n' + encoded(self.packet['documents'])
            self.reviews[key] = self.ask('four-riders-review-' + proposal['stage'], prompt, REVIEW)
        decision = self.reviews[key][rider]
        return Review(decision['decision'], 'Model semantic review: ' + decision['note'])


def run_integration(run, packet, public, sources, backend, max_seconds=2700):
    graph.init(run, 'Integrate subsequent results while preserving question scope and open obligations.',
               'Which questions do the later results support, and which compositions are justified?', max_steps=5)
    workflow = AnswerIntegrationWorkflow(run, packet, public, sources, backend)
    state = Engine(run, workflow, workflow, workflow, limits=Limits(
        max_attempts=5, max_result_revisions=1, max_unproductive_attempts=2,
        max_seconds=max_seconds)).run()
    state.update(semantic_calls=workflow.calls, evaluation_arm='additional_review_not_matched_budget',
                 fresh_lean_check=False, scope='Reported results and reviewed interpretations, not scientific proof.')
    (run / 'integration_result.json').write_text(encoded(state) + '\n')
    return state
