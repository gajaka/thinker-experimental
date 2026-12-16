"""A bounded research policy over explicitly supplied, scoped implications.

This is backward chaining and a deterministic local scheduling policy, not
natural-language interpretation or a theorem prover. Reviewed input supports
and procedure-specific evidence checkers are trusted boundaries. The ordinary
Engine still owns execution, all Rider gates and journal admission.
"""
import copy
from dataclasses import asdict, dataclass
import hashlib
import json

from .contracts import Plan, Result, Review, Stop


class ObligationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ObligationError(message)


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def distinct(values, label):
    require(isinstance(values, list) and all(isinstance(x, str) and x for x in values), label)
    require(len(values) == len(set(values)), 'Duplicate ' + label)


class Knowledge:
    """Interpret the immutable catalog and accepted receipts in a graph snapshot."""

    def __init__(self, graph, catalog_id):
        self.graph = graph
        self.nodes = {n['id']: n for n in graph['nodes']}
        require(catalog_id in self.nodes, 'Missing obligation catalog')
        self.catalog_id = catalog_id
        node = self.nodes[catalog_id]
        require(node['kind'] == 'construction', 'Catalog must be a construction')
        self.context = node['context']
        self.catalog = copy.deepcopy(node['obligation_catalog'])
        c = self.catalog
        require(set(c) == {'version', 'target', 'questions', 'givens', 'rules', 'procedures'},
                'Unknown or missing catalog fields')
        require(c['version'] == 1, 'Unsupported obligation catalog')
        self.hash = fingerprint(c)
        self.questions = c['questions']
        require(isinstance(self.questions, dict) and 0 < len(self.questions) <= 256, 'Expected 1..256 claims')
        require(len(set(self.questions.values())) == len(self.questions), 'Each claim needs its own question')
        require(c['target'] in self.questions, 'Unknown target claim')
        self.target = c['target']
        self.criteria = 'Establish %s in context %s.' % (self.target, self.context)
        for claim, question in self.questions.items():
            self._node(claim, {'claim'})
            q = self._node(question, {'question'})
            require(not q['assumption_ids'], 'Discharge assumptions as explicit claim premises')
            require(q['composition']['mode'] in {'leaf', 'custom'},
                    'Use a custom composition for alternative implication routes')
        self.rules = self._entries(c['rules'], 'rules')
        self.procedures = self._entries(c['procedures'], 'procedures')
        require(not (set(self.rules) & set(self.procedures)), 'Rule/procedure identities overlap')
        for r in self.rules.values():
            require(set(r) == {'id', 'premises', 'conclusion', 'support'}, 'Invalid rule contract')
            self._claims(r['premises'])
            require(bool(r['premises']), 'Nullary rules belong in reviewed givens')
            require(r['conclusion'] in self.questions, 'Unknown rule conclusion')
            self._support(r['support'], rule=True)
        for p in self.procedures.values():
            require(set(p) == {'id', 'claim', 'requires', 'cost', 'method', 'spec'}, 'Invalid procedure contract')
            require(p['claim'] in self.questions, 'Unknown procedure claim')
            self._claims(p['requires'])
            require(type(p['cost']) is int and p['cost'] > 0, 'Procedure cost must be a positive integer estimate')
            require(isinstance(p['method'], str) and p['method'], 'Missing procedure method')
            require(isinstance(p['spec'], dict), 'Procedure spec must be structured')
        self.supports = {}  # claim -> verdict -> sorted support IDs
        self.receipts = {}  # support ID -> (claim, verdict)
        for given in c['givens']:
            require(set(given) == {'claim', 'verdict', 'support'}, 'Invalid given')
            self._support(given['support'])
            self._learn(given['claim'], given['verdict'], given['support'])
        pending = []
        self.attempted = set()
        for n in self.nodes.values():
            if 'obligation_result' in n and n['obligation_result'].get('catalog') == catalog_id:
                pending.append(n)
            if 'obligation_attempt' in n and n['obligation_attempt'].get('catalog') == catalog_id:
                a = n['obligation_attempt']
                require(a['catalog_hash'] == self.hash, 'Attempt belongs to a different catalog version')
                require(a['procedure'] in self.procedures, 'Unknown attempted procedure')
                require(a['outcome'] in {'inconclusive', 'tool_failure'}, 'Invalid unsuccessful attempt')
                self.attempted.add(a['procedure'])
        # Receipts may be stored in any order. Dependency cycles cannot bootstrap knowledge.
        while pending:
            consumed = []
            for n in pending:
                r = n['obligation_result']
                require(r['catalog_hash'] == self.hash, 'Result belongs to a different catalog version')
                self._support(n['id'])
                kind, ref = r['via']['kind'], r['via']['id']
                require(kind in {'derive', 'check'}, 'Unknown result method')
                source = (self.rules if kind == 'derive' else self.procedures).get(ref)
                require(source is not None, 'Unknown result procedure/rule')
                claim = source['conclusion'] if kind == 'derive' else source['claim']
                premises = source['premises'] if kind == 'derive' else source['requires']
                require(r['claim'] == claim and set(r['premises']) == set(premises), 'Result contract mismatch')
                if not all(i in self.receipts for i in r['premises'].values()):
                    continue
                require(all(self.receipts[i] == (p, 'established') for p, i in r['premises'].items()),
                        'Premise is not established for the exact claim')
                if kind == 'derive':
                    require(r['verdict'] == 'established', 'Implications do not refute their conclusions')
                    expected = set(r['premises'].values()) | {source['support']}
                    require(any(set(j['premises']) == expected and j['premise_mode'] == 'all'
                                and j['conclusions'] == [n['id']] for j in graph['inferences']),
                            'Derived receipt lacks its joint inference')
                self._learn(claim, r['verdict'], n['id'])
                consumed.append(n)
            require(bool(consumed), 'Unfounded or cyclic result receipts')
            pending = [n for n in pending if n not in consumed]
        self.conflicts = sorted(c for c, sides in self.supports.items() if len(sides) > 1)
        for r in self.rules.values():
            if self.status(r['conclusion']) == 'refuted' and all(self.status(p) == 'established' for p in r['premises']):
                self.conflicts.append(r['conclusion'])
        self.conflicts = sorted(set(self.conflicts))

    def _entries(self, values, label):
        require(isinstance(values, list) and len(values) <= 512, 'Too many ' + label)
        distinct([x['id'] for x in values], label)
        return {x['id']: x for x in values}

    def _node(self, ident, kinds):
        require(ident in self.nodes, 'Unknown node: ' + str(ident))
        n = self.nodes[ident]
        require(n['kind'] in kinds and n['context'] == self.context, 'Node kind/context mismatch: ' + ident)
        return n

    def _support(self, ident, rule=False):
        n = self._node(ident, {'claim', 'insight', 'invariant', 'counterexample'})
        statuses = {'derived', 'formal_record'} if rule else {'observed', 'derived', 'formal_record'}
        require(n.get('status') in statuses and n.get('evidence_ids'), 'Unsupported input: ' + ident)
        for e in n['evidence_ids']:
            self._node(e, {'evidence'})
        # Evidence files and hashes are checked by the graph journal on replay.
        return n

    def _claims(self, values):
        distinct(values, 'claim references')
        require(set(values) <= set(self.questions), 'Unknown claim reference')

    def _learn(self, claim, verdict, support):
        require(claim in self.questions, 'Unknown supported claim')
        require(verdict in {'established', 'refuted'}, 'Unknown claim verdict')
        require(support not in self.receipts, 'A support ID cannot stand for multiple judgments')
        self.receipts[support] = (claim, verdict)
        self.supports.setdefault(claim, {}).setdefault(verdict, []).append(support)

    def status(self, claim):
        sides = self.supports.get(claim, {})
        return 'conflict' if len(sides) > 1 else next(iter(sides), 'open')

    def proof(self, claim):
        require(self.status(claim) == 'established', 'Unproved premise: ' + claim)
        return sorted(self.supports[claim]['established'])[0]

    def frontier(self):
        """Open ancestors of the target along routes with no refuted premise."""
        needed, todo, blocked = set(), [self.target], []
        while todo:
            claim = todo.pop()
            if claim in needed or self.status(claim) != 'open':
                continue
            needed.add(claim)
            for r in sorted(self.rules.values(), key=lambda r: r['id']):
                if r['conclusion'] != claim:
                    continue
                bad = [p for p in r['premises'] if self.status(p) == 'refuted']
                if bad:
                    blocked.append({'rule': r['id'], 'refuted_premises': bad})
                else:
                    todo.extend(r['premises'])
            for p in self.procedures.values():
                if p['claim'] == claim and p['id'] not in self.attempted:
                    if all(self.status(r) != 'refuted' for r in p['requires']):
                        todo.extend(p['requires'])
        return sorted(needed), blocked


class ObligationPlanner:
    """Prefer available deductions, then lower declared-cost executable checks.

    The cost is a scheduling estimate, not a truth/interestingness score. There
    is no success probability, total-path-cost optimization or learned policy.
    """
    def __init__(self, catalog_id):
        self.catalog_id = catalog_id

    def inspect(self, view):
        k = Knowledge(view.graph, self.catalog_id)
        needed, blocked = k.frontier()
        return k, needed, blocked

    def decide(self, view):
        k, needed, blocked = self.inspect(view)
        if view.feedback:
            return Stop('blocked', 'A prior admission/review failure needs correction before further execution.')
        if k.conflicts:
            return Stop('blocked', 'Conflicting supported judgments require review: ' + ', '.join(k.conflicts))
        if k.status(k.target) == 'established':
            if view.completion_criteria != k.criteria:
                return Stop('partial', 'The target is established, but the declared broader completion criterion is not checked.')
            return Stop('complete', k.criteria, [k.proof(k.target)])
        if k.status(k.target) == 'refuted':
            return Stop('partial', 'The target is refuted in this context; the positive goal is not achieved.',
                        sorted(k.supports[k.target]['refuted']))
        candidates = []
        for kind, entries in [('derive', k.rules), ('check', k.procedures)]:
            for entry in entries.values():
                claim = entry['conclusion'] if kind == 'derive' else entry['claim']
                premises = entry['premises'] if kind == 'derive' else entry['requires']
                if claim not in needed or (kind == 'check' and entry['id'] in k.attempted):
                    continue
                if not all(k.status(p) == 'established' for p in premises):
                    continue
                candidates.append(self._candidate(k, kind, entry, blocked))
        if not candidates:
            return Stop('blocked', 'No untried executable route for the open obligations %s. Blocked rules: %s. '
                        'No conclusion is licensed by missing premises.' % (needed, blocked))
        candidates.sort(key=lambda a: (a['obligation_action']['kind'] != 'derive',
                                      a['obligation_action']['cost'], a['id']))
        return Plan(candidates, candidates[0]['id'],
                    'Prefer a deduction whose premises are established; otherwise choose the lowest declared '
                    'local check cost. Stable IDs break ties. This is a bounded heuristic, not an optimal research policy.')

    def _candidate(self, k, kind, entry, blocked):
        claim = entry['conclusion'] if kind == 'derive' else entry['claim']
        premises = entry['premises'] if kind == 'derive' else entry['requires']
        ident = '%s:%s' % (kind, entry['id'])
        outcomes = {
            'established': 'Record this exact claim. Recompute which implication premises are now available.',
            'refuted': 'Record a checked refutation of this claim only. Block routes requiring it; do not refute their conclusions.',
            'inconclusive': 'Retain the obligation. Record this attempt and consider another registered procedure.',
            'tool_failure': 'Retain the obligation. Record the diagnostic; it establishes no scientific claim.'}
        if kind == 'derive':
            outcomes = {'established': 'Apply only this reviewed implication using all its supported premises.'}
        assumptions = {p: k.proof(p) for p in premises}
        return dict(id=ident, action='%s %s using %s' % (kind.title(), claim, entry['id']),
                    skill='thinker-insight' if kind == 'derive' else 'thinker-justification',
                    operation='derive' if kind == 'derive' else 'attempt_proof',
                    targets=[k.questions[claim]],
                    expected_gain='Resolve %s, an open obligation on a possible route to %s.' % (claim, k.target),
                    cost='No new search' if kind == 'derive' else str(entry['cost']) + ' declared work units',
                    reason='All execution prerequisites have scoped support; the target claim is still open.',
                    evidence_plan='Retain a joint inference' if kind == 'derive' else 'Run the registered procedure and its evidence validator',
                    obligation_action=dict(catalog=k.catalog_id, catalog_hash=k.hash, kind=kind,
                                           ref=entry['id'], claim=claim, premises=assumptions,
                                           cost=0 if kind == 'derive' else entry['cost']),
                    riders=dict(question=k.questions[claim], assumptions=assumptions,
                                insight=outcomes, justification='Admit only validated evidence for the exact contract.'),
                    blocked_routes=blocked,
                    rejected_shortcut='Asserting the target from an implication with open premises is unsupported.')


@dataclass(frozen=True)
class Finding:
    verdict: str  # established, refuted, inconclusive, tool_failure
    payload: dict


@dataclass(frozen=True)
class Method:
    """Trusted in-process code, supplied explicitly; no dynamic code loading."""
    run: object  # (procedure, graph) -> Finding
    verify: object  # (procedure, graph, finding) -> bool


class ObligationExecutor:
    def __init__(self, catalog_id, methods):
        self.catalog_id, self.methods = catalog_id, dict(methods)

    def execute(self, view, action, skill, workspace):
        k = Knowledge(view.graph, self.catalog_id)
        a = action['obligation_action']
        if a['kind'] == 'derive':
            finding = Finding('established', {'premises': a['premises']})
        else:
            p = k.procedures[a['ref']]
            require(p['method'] in self.methods, 'No implementation for procedure method ' + p['method'])
            try:
                finding = self.methods[p['method']].run(copy.deepcopy(p), copy.deepcopy(view.graph))
                require(isinstance(finding, Finding), 'Procedure must return a Finding')
                require(finding.verdict in {'established', 'refuted', 'inconclusive', 'tool_failure'}, 'Invalid procedure verdict')
                require(isinstance(finding.payload, dict), 'Procedure evidence must be structured')
                json.dumps(asdict(finding))
            except Exception as exc:
                finding = Finding('tool_failure', {'error': '%s: %s' % (type(exc).__name__, exc)})
        payload = dict(action=a, finding=asdict(finding))
        artifact = workspace / 'obligation.json'
        artifact.write_text(json.dumps(payload, indent=2, sort_keys=True) + '\n')
        return result_for(k, action, finding, artifact, workspace.parents[2])

    def revise(self, view, action, skill, result, feedback, workspace):
        # No automatic reinterpretation or rerunning of a rejected proof.
        return result


def result_for(k, action, finding, artifact, run):
    """Canonical delta: callers cannot smuggle unrelated conclusions into a result."""
    a = action['obligation_action']
    suffix = fingerprint({'action': a, 'artifact': str(artifact.relative_to(run))})[:20]
    eid, rid = 'OE-' + suffix, 'OR-' + suffix
    common = dict(context=k.context, origin='Bounded obligation policy; explicit contract and recorded execution')
    evidence = dict(common, id=eid, kind='evidence', title='Obligation execution record',
                    content='Exact procedure input and returned evidence; scope is the catalog context.',
                    evidence_kind='derivation' if a['kind'] == 'derive' else 'experiment',
                    locator='obligation.json', artifact=dict(path=str(artifact.relative_to(run)),
                        sha256=hashlib.sha256(artifact.read_bytes()).hexdigest()))
    if finding.verdict in {'inconclusive', 'tool_failure'}:
        note = dict(common, id=rid, kind='limitation', title='Unresolved attempt',
                    content='Procedure %s did not decide %s.' % (a['ref'], a['claim']),
                    obligation_attempt=dict(catalog=k.catalog_id, catalog_hash=k.hash,
                                            procedure=a['ref'], outcome=finding.verdict))
        return Result(finding.verdict, note['content'], dict(add_nodes=[evidence, note], add_relations=[
            dict(id='OL-' + suffix, source=rid, target=eid, type='has_source', reason='Recorded unresolved attempt.')]), [eid])
    receipt = dict(catalog=k.catalog_id, catalog_hash=k.hash, claim=a['claim'], verdict=finding.verdict,
                   via=dict(kind=a['kind'], id=a['ref']), premises=a['premises'])
    node = dict(common, id=rid, kind='claim', title='%s: %s' % (a['claim'], finding.verdict),
                content='The exact scoped catalog claim %s is %s.' % (a['claim'], finding.verdict),
                status='derived' if a['kind'] == 'derive' else 'observed',
                evidence_ids=[eid], obligation_result=receipt)
    delta = dict(add_nodes=[evidence, node], update_questions=[dict(id=k.questions[a['claim']],
                 reason='Evidence validated for the exact claim; no other question is closed.',
                 changes=dict(answer_status='answered_yes' if finding.verdict == 'established' else 'answered_no',
                              answer_ids=[rid]))])
    if a['kind'] == 'derive':
        rule = k.rules[a['ref']]
        delta['add_inferences'] = [dict(id='OI-' + suffix, premise_mode='all',
            premises=[rule['support']] + [a['premises'][p] for p in rule['premises']], conclusions=[rid],
            evidence_ids=[eid], rule='Apply the reviewed catalog implication %s with every premise established.' % rule['id'])]
    return Result('progress' if finding.verdict == 'established' else 'negative_result', node['content'], delta, [eid])


class ObligationReviewer:
    """Four typed checks for this fragment, not general semantic Rider judgment."""
    def __init__(self, catalog_id, methods, run):
        self.catalog_id, self.methods, self.run = catalog_id, dict(methods), run.resolve()

    def assess(self, rider, instructions, context):
        try:
            require(rider in {'question', 'assumptions', 'insight', 'justification'}, 'Unknown Rider')
            k = Knowledge(context.view.graph, self.catalog_id)
            require(not k.conflicts, 'Conflicting judgments')
            planned = ObligationPlanner(self.catalog_id).decide(context.view)
            if context.stage == 'completion':
                require(isinstance(planned, Stop) and planned.status == 'complete'
                        and context.proposal == asdict(planned), 'Unsupported completion')
                return Review('admit', 'Exact target has supported evidence in the catalog context; no broader goal asserted.')
            require(isinstance(planned, Plan) and context.proposal == asdict(planned),
                    'Proposal is stale or differs from the declared selection policy')
            action = next(c for c in planned.candidates if c['id'] == planned.selected)
            a = action['obligation_action']
            require(context.skill is not None and context.skill.name == action['skill']
                    and context.skill.operation == action['operation'], 'Skill does not match the action')
            if a['kind'] == 'check':
                p = k.procedures[a['ref']]
                require(p['method'] in self.methods, 'Procedure implementation is unavailable')
            if context.stage == 'after':
                self._check_result(k, action, context.result, rider, context.view.graph)
            elif context.stage != 'before':
                raise ObligationError('Unknown review stage')
            notes = {
                'question': 'Exact claim %s and question %s; delta cannot close unrelated questions.' % (a['claim'], action['targets'][0]),
                'assumptions': 'All procedure/inference premises have exact-context supports: %s.' % a['premises'],
                'insight': 'Action lies on an open target route. Outcomes and their consequences were recorded before execution.',
                'justification': 'Scoped input bindings checked; after execution, procedure evidence or all inference premises are validated.'}
            return Review('admit', notes[rider])
        except (ObligationError, KeyError, TypeError, ValueError, OSError) as exc:
            return Review('revise', str(exc))

    def _check_result(self, k, action, result, rider, graph):
        require(isinstance(result, Result), 'Missing execution result')
        if result.outcome == 'tool_failure' and not result.delta:
            require(not result.delta and not result.evidence_ids, 'Tool failure must not assert a claim')
            return
        evidences = [n for n in result.delta.get('add_nodes', []) if n['kind'] == 'evidence']
        require(len(evidences) == 1, 'Expected one execution artifact')
        e = evidences[0]
        path = (self.run / e['artifact']['path']).resolve()
        require(path.is_relative_to(self.run), 'Evidence escapes the run')
        raw = path.read_bytes()
        require(hashlib.sha256(raw).hexdigest() == e['artifact']['sha256'], 'Evidence hash mismatch')
        record = json.loads(raw)
        require(record['action'] == action['obligation_action'], 'Evidence is for a different action')
        finding = Finding(**record['finding'])
        require(finding.verdict in {'established', 'refuted', 'inconclusive', 'tool_failure'}, 'Invalid finding')
        require(result == result_for(k, action, finding, path, self.run), 'Result exceeds or differs from its exact evidence')
        if rider == 'justification':
            a = action['obligation_action']
            if a['kind'] == 'derive':
                require(finding == Finding('established', {'premises': a['premises']}), 'Invalid inference receipt')
            else:
                p = k.procedures[a['ref']]
                if finding.verdict == 'tool_failure':
                    require(bool(finding.payload.get('error')), 'Missing tool diagnostic')
                else:
                    try:
                        valid = self.methods[p['method']].verify(copy.deepcopy(p), copy.deepcopy(graph), finding)
                    except Exception as exc:
                        raise ObligationError('Evidence validator failed: %s' % exc) from exc
                    require(valid is True, 'Procedure evidence failed its registered validator')
