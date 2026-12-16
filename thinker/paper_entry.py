"""Paper -> semantic questions -> canonical graph -> proposed research directions.

The existing Engine owns admission and journal writes. The model supplies
semantic hypotheses; exact anchors and structural checks never certify them.
"""
import hashlib
import json
from pathlib import Path
import re

from .contracts import Limits, Plan, Result, Review, Stop
from .engine import Engine
from .paper_model import EXTRACTION, DIRECTIONS, REVIEW, validate, extraction_span_schema
from .paper_source import capture, anchor
from .store import graph, read_graph


def encoded(value): return json.dumps(value, ensure_ascii=False, sort_keys=True)


def semantic_view(value):
    """Remove execution metadata and duplicate quote serialization, not semantics."""
    if isinstance(value, list):
        return [semantic_view(x) for x in value]
    if not isinstance(value, dict):
        return value
    excluded = {'skills'} if 'nodes' in value else set()
    if 'anchors' in value and value.get('locator') == encoded(value['anchors']):
        excluded.add('locator')  # anchors already carry the identical source content
    return {k: semantic_view(v) for k, v in value.items() if k not in excluded}


def source_view(source):
    if source.get('citation_mode') == 'spans':
        return [dict(span_id=s['id'], page=s['page'], text=s['text']) for s in source['spans']]
    return source['segments']


class PaperWorkflow:
    def __init__(self, run, source, backend, focus=''):
        self.run, self.source, self.backend, self.focus = Path(run), source, backend, focus
        self.source_digest = graph.digest(self.run / 'artifacts/paper/source.json')
        self.calls, self.reviews = 0, {}
        self.previous = {}
        self.review_inputs = {}

    def ask(self, purpose, prompt, schema):
        self.calls += 1
        folder = self.run / ('artifacts/model/call-%03d' % self.calls)
        value = self.backend.ask(purpose, prompt, schema, folder)
        validate(value, schema)
        folder.mkdir(parents=True, exist_ok=True)
        self.last_response = folder / 'structured-result.json'
        self.last_response.write_text(encoded(value) + '\n')
        return value

    def decide(self, view):
        if view.feedback:
            return Stop('blocked', 'Paper stage rejected. Inspect retained feedback; no automatic unbounded retry.')
        stage = view.graph['revision']
        if stage >= 2:
            return Stop('partial', 'Paper reading and direction proposal finished; research questions remain unresolved.')
        skill, operation = (('thinker-question-structure', 'decompose') if stage == 0
                            else ('thinker-question-explore', 'brainstorm'))
        candidate = dict(id='read-paper' if stage == 0 else 'propose-directions',
                         action='Extract and organize paper questions' if stage == 0 else
                                'Generate and provisionally compare research directions',
                         skill=skill, operation=operation, targets=['Q0'],
                         expected_gain='Source-grounded question graph' if stage == 0 else
                                       'Several distinct next investigations with a conditional preference',
                         cost='Bounded semantic call and Four Riders review',
                         reason='Questions must come from the supplied paper before follow-ups are proposed.',
                         evidence_plan='Retain source, exact anchors, model requests, responses and review notes.')
        return Plan([candidate], candidate['id'], candidate['reason'])

    def execute(self, view, action, skill, workspace):
        return self._execute(view, skill, [])

    def revise(self, view, action, skill, result, feedback, workspace):
        # Interpretation revision only; no experiment or external measurement is rerun.
        return self._execute(view, skill, [dict(previous_outcome=result.outcome,
                                               previous_summary=result.summary), *feedback])

    def _execute(self, view, skill, feedback):
        if view.graph['revision'] == 0:
            prompt = '''Read the entire supplied extracted paper text. Extract its research questions,
including subquestions when warranted, assumptions and reported findings. Do not invent a fixed number.
Use IDs Q1..., A1..., C1... and parent_ids for shared subquestions; never use Q0.
An explicit question must actually be posed in the cited passage. Reconstructed
questions are your interpretation of an objective/result, not an author's quotation.
All questions, assumptions and claims need exact verbatim quotes from the supplied
segments, each unique within its segment and at least 12 characters after trimming.
Prefer short prose spans of 30–200 characters when they support the statement.
Copy the extracted text literally: preserve newlines, line-break hyphens, spaces,
ligatures and mathematical glyphs. Do not join a hyphenated word or reconstruct
equation layout inside a quote. A paraphrase belongs in your interpretation fields.
Check every citation, including additional citations, against its named segment.
Keep scope, acceptance criteria and assumptions explicit. Parent composition is
interpretive, not a theorem. Claims are reports of what the paper says, not verified
scientific facts. reported_answer_ids refer only to extracted claims; distinguish
reported_answer, partial, open and unclear. Do not generate follow-up research yet.
For BOTH reported_answer and partial, reported_answer_ids MUST be nonempty and
identify claims that actually answer that particular question. For open/unclear,
the list MUST be empty. Do not copy an unrelated claim ID to satisfy the field.
Assumptions are premises required for a result, not a list of background facts or
the results themselves. Separate these roles. Preserve quantifiers and domains.
Express any mathematical formula unambiguously with parentheses. Extracted PDF
equations can lose spatial structure: do not guess missing radicals, subscripts
or fractions. When uncertain, describe the result qualitatively, retain its source
and explicitly state what requires checking against the typeset equation.
An answer_contract describes what an answer must establish; it is not an assertion
that your expected answer is true. Prefer faithful central questions over redundant
restatements of every paragraph. No particular number of objects is required.
Include extraction limitations, especially diagrams, equations and incomplete context.
Do not conflate a missing evaluation with an author-posed open question.
'''
            schema, kind = EXTRACTION, 'extraction'
            if self.source.get('citation_mode') == 'spans':
                start = prompt.index('All questions, assumptions and claims need')
                end = prompt.index('Keep scope, acceptance criteria')
                prompt = (prompt[:start] + '''All questions, assumptions and claims require source references of the form
{"span_id": "ID_FROM_SOURCE"}. Select the provided span IDs; do NOT copy, edit,
normalize or generate quotation text. The program retrieves the exact source.
Choose passages that actually support each statement, including qualifications
and domain restrictions. A valid ID alone does not establish semantic support.
''' + prompt[end:])
                schema = extraction_span_schema([s['id'] for s in self.source['spans']])
                kind = 'extraction-spans'
            prompt += '\nSelected skill:\n' + skill.instructions
            prompt += '\nFocus (optional): ' + self.focus + '\nSOURCE:\n' + encoded(source_view(self.source))
        else:
            prompt = '''From the accepted paper graph, propose distinct worthwhile next research
questions. You must formulate them yourself: no candidate list has been supplied.
Use IDs D1..., existing question/claim/assumption/limitation/goal IDs in basis_ids,
including at least one substantive extracted question/claim/assumption/limitation
(not just G0 or Q0), and say what positive AND negative
results would change. State added assumptions, feasible first action, acceptance
criteria and novelty limits. Prioritize using question clarity, assumption risk,
potential insight and attainable justification. Choose selected_id only when you
can explain a conditional preference; otherwise use an empty string and explain
the tie/missing information. Compare alternatives explicitly. No claim of a globally
best direction, originality, new experiment, proof or calibrated probability.
These are generated candidate questions, never quotations from the authors.
'''
            prompt += '\nSelected skill:\n' + skill.instructions
            prompt += '\nFocus: ' + self.focus + '\nACCEPTED GRAPH:\n' + encoded(semantic_view(view.graph))
            schema, kind = DIRECTIONS, 'directions'
        if feedback:
            prompt += '\nRevise your interpretation to address this feedback:\n' + encoded(feedback)
            if kind in self.previous:
                prompt += '\nPREVIOUS PROPOSAL (untrusted; revise affected claims and dependencies):\n' + encoded(self.previous[kind])
        value = self.ask(kind, prompt, schema)
        self.previous[kind] = value
        validate(value, schema)
        delta = self.extraction_delta(value) if kind.startswith('extraction') else self.direction_delta(value, view.graph)
        delta['add_nodes'].append(dict(id='E-model-' + kind, kind='evidence',
            title='Recorded model ' + kind, content='Provenance of an interpretation, not proof of its truth.',
            context='C0', origin='Thinker model call', evidence_kind='source',
            locator='Structured model response; requests and backend receipts in the same folder.',
            artifact=dict(path=str(self.last_response.relative_to(self.run)), sha256=graph.digest(self.last_response))))
        # Review the exact semantic proposal once, before its deterministic graph
        # expansion duplicates it in nodes, edges, source anchors and locators.
        key = hashlib.sha256(encoded(delta).encode()).hexdigest()
        self.review_inputs[key] = value
        return Result('progress', 'Source-grounded paper interpretation' if kind.startswith('extraction') else
                      'Provisional research alternatives; no new research result established', delta,
                      [n['id'] for n in delta['add_nodes'] if n['kind'] == 'evidence'])

    def evidence(self, ident, citations):
        if not citations:
            raise ValueError('Source-bound object requires citations: ' + ident)
        anchors = [anchor(self.source, c) for c in citations]
        return dict(id='E-' + ident, kind='evidence', title='Source for ' + ident,
                    content='Exact source spans support attribution, not scientific truth.',
                    context='C0', origin='deterministic source anchoring', evidence_kind='source',
                    locator=encoded(anchors), anchors=anchors,
                    artifact=dict(path='artifacts/paper/source.json',
                                  sha256=self.source_digest))

    @staticmethod
    def relation(source, kind, target, reason, number):
        return dict(id='R-paper-' + str(number), source=source, type=kind, target=target, reason=reason)

    def extraction_delta(self, value):
        if not value['questions']:
            raise ValueError('No grounded question extracted; do not manufacture a successful reading')
        # Return every anchoring defect in the bounded revision request. Reporting
        # only the first can consume that revision while leaving other defects
        # undisclosed. Never normalize a quote or alter the captured source.
        citation_errors = []
        for label in ('assumptions', 'claims', 'questions'):
            for item in value[label]:
                if not item['citations']:
                    citation_errors.append(item['id'] + ': missing citations')
                for index, citation in enumerate(item['citations'], 1):
                    try:
                        anchor(self.source, citation)
                    except ValueError as error:
                        citation_errors.append('%s citation %d (%s): %s' %
                            (item['id'], index, citation.get('span_id', citation.get('segment_id', '?')), error))
        if citation_errors:
            raise ValueError('Source citation validation failed:\n' + '\n'.join(citation_errors))
        ids = set()
        for label, prefix in (('assumptions', 'A'), ('claims', 'C'), ('questions', 'Q')):
            for item in value[label]:
                if not re.fullmatch(prefix + r'[1-9][0-9]*', item['id']) or item['id'] in ids:
                    raise ValueError('Invalid/duplicate paper object ID')
                ids.add(item['id'])
        assumptions = {a['id'] for a in value['assumptions']}
        claims = {a['id'] for a in value['claims']}
        questions = {a['id'] for a in value['questions']}
        reference_errors = []
        for item in value['questions']:
            qid = item['id']
            missing = (set(item['assumption_ids']) - assumptions) | (set(item['reported_answer_ids']) - claims)
            if missing:
                reference_errors.append(qid + ': unknown assumption/claim IDs: ' + ', '.join(sorted(missing)))
            if item['paper_answer_status'] in ('reported_answer', 'partial') and not item['reported_answer_ids']:
                reference_errors.append(qid + ': paper_answer_status=' + item['paper_answer_status'] +
                    ' requires nonempty reported_answer_ids pointing to source-supported claims that answer THIS question; otherwise reconsider the answer status.')
            if item['paper_answer_status'] in ('open', 'unclear') and item['reported_answer_ids']:
                reference_errors.append(qid + ': open/unclear status requires empty reported_answer_ids.')
            for parent in item['parent_ids']:
                if parent not in questions or parent == qid:
                    reference_errors.append(qid + ': invalid parent_id: ' + parent)
        if reference_errors:
            raise ValueError('Question reference validation failed:\n' + '\n'.join(reference_errors))
        nodes, relations, pairs = [dict(id='E-paper-original', kind='evidence', title='Original paper bytes',
            content='Unmodified paper supplied to Thinker.', context='C0', origin='user-supplied source',
            evidence_kind='source', locator=self.source['original_name'],
            artifact=dict(path=self.source['original_path'], sha256=self.source['original_sha256']))], [], []
        for label, kind in (('assumptions', 'assumption'), ('claims', 'claim'), ('questions', 'question')):
            for item in value[label]:
                evidence = self.evidence(item['id'], item['citations'])
                if kind == 'question':
                    n = graph.question(item['id'], item['question'], purpose=item['purpose'])
                    n.update(origin='paper ' + item['kind'] + ' question, model interpretation',
                             meaning=item['meaning'], answer_contract=item['answer_contract'],
                             expected_insight=item['expected_insight'], assumption_ids=item['assumption_ids'],
                             extraction_kind=item['kind'], paper_answer_status=item['paper_answer_status'],
                             reported_answer_ids=item['reported_answer_ids'], scope=item['scope'])
                    if not set(item['assumption_ids']) <= assumptions or not set(item['reported_answer_ids']) <= claims:
                        raise ValueError('Question references a missing assumption/reported claim')
                    if item['paper_answer_status'] in ('reported_answer', 'partial') and not item['reported_answer_ids']:
                        raise ValueError('Reported answer requires source-supported claim IDs')
                    if item['paper_answer_status'] in ('open', 'unclear') and item['reported_answer_ids']:
                        raise ValueError('Open/unclear paper answer must not silently attach an answer')
                    for parent in item['parent_ids']:
                        if parent not in questions or parent == item['id']:
                            raise ValueError('Invalid subquestion parent')
                        pairs.append((parent, item['id']))
                        relations.append(self.relation(item['id'], 'refines', parent,
                            'Model-proposed subquestion; requires its stated scope and answer contract.', len(relations)))
                    for answer in item['reported_answer_ids']:
                        relations.append(self.relation(answer, 'supports', item['id'],
                            'The paper reports this response; no independent answer verification.', len(relations)))
                    for assumption in item['assumption_ids']:
                        relations.append(self.relation(item['id'], 'depends_on', assumption,
                            'Scoped assumption recorded by paper interpretation.', len(relations)))
                else:
                    n = dict(id=item['id'], kind=kind, title=item['statement'], content=item['statement'],
                             context='C0', origin='paper report interpreted by model', scope=item['scope'])
                    if kind == 'claim':
                        n.update(status='reported', evidence_ids=[evidence['id']])
                nodes += [evidence, n]
                relations.append(self.relation(item['id'], 'has_source', evidence['id'],
                                              'Exact text provenance.', len(relations)))
        graph.acyclic(pairs, 'extracted subquestions')
        for n in nodes:
            children = list(dict.fromkeys(b for a, b in pairs if a == n['id']))
            if children:
                n['composition'] = dict(mode='custom', children=children,
                    rule='Interpretive decomposition: child findings must be reconciled with the parent scope; no automatic closure.')
        nodes.append(dict(id='L-paper', kind='limitation', title='Reading scope', context='C0',
                          origin='model and extractor', content=self.source['coverage'] + '\n' + '\n'.join(value['limitations'])))
        top = [q['id'] for q in value['questions'] if not q['parent_ids']]
        return dict(add_nodes=nodes, add_relations=relations, update_questions=[dict(id='Q0',
                    reason='Organize questions from the paper while leaving their scientific answers open.',
                    changes=dict(composition=dict(mode='custom', children=top,
                        rule='A reading map, not a conjunction of proved scientific results.')))])

    def direction_delta(self, value, current):
        known = {n['id'] for n in current['nodes'] if n['kind'] in
                 ('question', 'claim', 'assumption', 'limitation', 'goal')}
        ids = [d['id'] for d in value['directions']]
        if len(ids) != len(set(ids)) or any(not re.fullmatch(r'D[1-9][0-9]*', i) for i in ids):
            raise ValueError('Invalid/duplicate direction ID')
        if value['selected_id'] and value['selected_id'] not in ids:
            raise ValueError('Selected direction was not proposed')
        if not value['comparison'].strip() or not value['uncertainty'].strip() or not value['reversal_condition'].strip():
            raise ValueError('Preference must retain comparison, uncertainty and reversal condition')
        nodes, relations = [], []
        for d in value['directions']:
            basis = set(d['basis_ids'])
            if not basis <= known or not basis - {'G0', 'Q0'}:
                raise ValueError('Direction basis must use existing substantive extracted graph IDs; goal alone is insufficient')
            n = graph.question(d['id'], d['question'], purpose=d['purpose'])
            n.update(origin='Thinker-generated follow-up; model proposal', extraction_kind='generated',
                     meaning=d['meaning'], scope=d['scope'], answer_contract=d['answer_contract'],
                     expected_insight=d['expected_insight'], proposal=d)
            assumption_ids = []
            for i, assumption in enumerate(d['assumptions'], 1):
                aid = d['id'] + '-A' + str(i)
                assumption_ids.append(aid)
                nodes.append(dict(id=aid, kind='assumption', title=assumption, content=assumption,
                                  context='C0', origin='proposed assumption; not established by paper'))
            n['assumption_ids'] = assumption_ids
            if d['id'] == value['selected_id']:
                n['interest'] = dict(level='high', reason='Provisional model preference: ' + value['comparison'],
                                     revisit_when=value['reversal_condition'])
            nodes.append(n)
            for basis in d['basis_ids']:
                relations.append(dict(id='R-direction-' + str(len(relations)), source=basis, type='opens',
                                      target=d['id'], reason='Proposed research continuation, not logical entailment.'))
        nodes.append(dict(id='D-assessment', kind='construction', title='Provisional direction comparison',
                          content=value['comparison'], context='C0', origin='model judgment, not an optimality proof',
                          assessment=value))
        return dict(add_nodes=nodes, add_relations=relations)

    def assess(self, rider, instructions, context):
        if context.stage == 'before':
            path = self.run / self.source['original_path']
            if (graph.digest(path) != self.source['original_sha256'] or
                graph.digest(self.run / 'artifacts/paper/source.json') != self.source_digest):
                return Review('revise', 'Original paper or captured text changed; reject this version.')
            return Review('admit', 'Bounded ' + context.proposal['selected'] +
                          ': source retained, no experiments or scientific answer closure authorized.')
        if context.result.outcome != 'progress':
            return Review('revise', 'Stage failed; no empty success admitted. Exact failure: ' + context.result.summary)
        key = hashlib.sha256(encoded(context.result.delta).encode()).hexdigest()
        if key not in self.reviews:
            rider_instructions = {}
            for r in graph.RIDERS:
                entry = next(e for e in context.view.graph['skills'] if e['name'] == 'thinker-' + r)
                rider_instructions[r] = (self.run / entry['artifact']['path']).read_text()
            prompt = '''Review the proposed graph delta using ALL FOUR Riders below.
These are semantic judgments, not proofs and not independent human review.
For each rider give a concise decision and concrete reasons (at most 800
characters). Name problematic object IDs and corrections. Do not repeat a
catalogue of claims or offer generic assurances that everything is supported.
Question: faithful meaning, scope, explicit/reconstructed/generated distinction,
subquestions and answer contracts. Assumptions: identify added/scoped premises.
Insight: distinct useful directions, conditional comparison, positive/negative results.
Justification: quotes support attribution, no findings promoted to verified truth,
no invented measurements, novelty or optimality claims. Reject substantive errors.
Check whether reported_answer_ids support the particular linked question, whether
premises have been mistaken for conclusions, and whether explicit questions are
actually posed in the cited source. Check mathematical scope and directional
claims; an upper bound is not an equality or a converse. PDF equation layout may
be ambiguous: an explicit limitation is preferable to a guessed formula.
Empty/limited findings and an honest abstention are permitted. Review the requested
stage only: extraction need not already supply research directions. Allow harmless
wording issues, but return revise for unsupported scope, source or answer claims.
'''
            prompt += '\nRIDER INSTRUCTIONS:\n' + encoded(rider_instructions)
            prompt += '\nSOURCE:\n' + encoded(source_view(self.source))
            if key in self.review_inputs:
                accepted = next((v for k, v in self.previous.items() if k.startswith('extraction')), None)
                if context.view.graph['revision'] > 0 and accepted is not None:
                    prompt += '\nACCEPTED PAPER INTERPRETATION:\n' + encoded(accepted)
                prompt += '\nPROPOSED INTERPRETATION (program checks graph mapping and source offsets separately):\n' + encoded(self.review_inputs[key])
            else:
                prompt += '\nCURRENT GRAPH:\n' + encoded(semantic_view(context.view.graph))
                prompt += '\nPROPOSED DELTA:\n' + encoded(semantic_view(context.result.delta))
            value = self.ask('four-riders-review', prompt, REVIEW)
            validate(value, REVIEW)
            self.reviews[key] = value
        r = self.reviews[key][rider]
        return Review(r['decision'], 'Model semantic review: ' + r['note'])


def report_markdown(run, source, state):
    g = read_graph(run)
    lines = ['# Thinker paper reading and research proposals', '',
             'Source: ' + source['original_name'], '',
             '**Scope:** source attribution and model-proposed interpretation; no fresh scientific or Lean proof.', '',
             'Engine status: ' + state['status'] + '. ' + state['reason'], '',
             '## Accepted question structure', '', '```text', graph.render(g).rstrip(), '```', '']
    for n in g['nodes']:
        if n['kind'] == 'question' and n['id'] != 'Q0':
            lines += ['## ' + n['id'] + ': ' + n['title'], '', 'Origin: ' + n['origin'], '',
                      'Meaning: ' + n['meaning'], '', 'Purpose: ' + n['purpose'], '',
                      'Scope: ' + n.get('scope', ''), '', 'Answer contract: ' + n['answer_contract'], '',
                      'Potential insight: ' + n['expected_insight'], '']
            if 'paper_answer_status' in n:
                lines += ['Paper response: ' + n['paper_answer_status'] + '; reported claims: ' +
                          ', '.join(n['reported_answer_ids']) + '.', '',
                          'Independent answer status: **open**.', '']
            if 'proposal' in n:
                for field in ('next_step', 'positive_result', 'negative_result', 'cost_and_feasibility', 'novelty_limit'):
                    lines += [field.replace('_', ' ').capitalize() + ': ' + n['proposal'][field], '']
        elif n['id'] == 'D-assessment':
            lines += ['## Conditional recommendation', '']
            for field in ('selected_id', 'comparison', 'uncertainty', 'reversal_condition'):
                lines += [field.replace('_', ' ').capitalize() + ': ' + (n['assessment'][field] or 'abstain'), '']
    lines += ['## Source and audit trail', '',
              'Exact page offsets and quotations are in graph evidence nodes. The journal is authoritative.', '',
              'All model prompts, structured responses, events and receipts: artifacts/model/.', '',
              'The model reviews its own family of outputs; this is not independent validation. ' + source['coverage'], '']
    (run / 'PAPER_REPORT.md').write_text('\n'.join(lines))


def run_paper(source_path, output, backend, focus='', *, citation_mode='spans'):
    run = Path(output).expanduser().resolve()
    # Never overwrite or reuse an old research run, including failed ones.
    run.mkdir(parents=True, exist_ok=False)
    source = capture(source_path, run, citation_mode=citation_mode)
    graph.init(run, 'Understand the supplied paper and propose worthwhile next investigations.',
               'What questions does this paper investigate, and what should be investigated next?', max_steps=4)
    workflow = PaperWorkflow(run, source, backend, focus)
    from .workspace import runtime_manifest
    (run / 'paper_runtime.json').write_text(json.dumps(runtime_manifest(), indent=2) + '\n')
    state = Engine(run, workflow, workflow, workflow,
                   limits=Limits(max_attempts=4, max_result_revisions=1,
                                 max_unproductive_attempts=2, max_seconds=1800)).run()
    state.update(paper_entry_version=2, citation_mode=citation_mode, source_sha256=source['original_sha256'],
                 semantic_calls=workflow.calls, questions=sum(n['kind'] == 'question' and n['id'] != 'Q0'
                 for n in read_graph(run)['nodes']), run=str(run))
    (run / 'paper_result.json').write_text(json.dumps(state, indent=2) + '\n')
    report_markdown(run, source, state)
    return state
