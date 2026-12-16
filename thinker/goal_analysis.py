"""Reusable checked operations, selected by the unchanged research planner.

The host supplies a typed problem, a goal and any decision policy. All goals
see the same operation catalogue. No paper identifier or expected answer is
used to choose a step. This is bounded goal-directed execution, not language
understanding, a learned utility function or a proof of Python correctness.
"""
from fractions import Fraction as F
import json
from pathlib import Path

from .contracts import Result
from .paper_analysis import interval_check, sha
from .research import Fact, Literal, Operation, Study, Handler, Registry, require, digest


# id, skill, operation, required positive facts, cost, control receipt
# These are reusable method dependencies, not a per-example execution trace.
METHODS = (
    ('source', 'thinker-check-input', 'bind', (), 0, True),
    ('region', 'thinker-check-region', 'intersect', ('source',), 1, False),
    ('frontier', 'thinker-compare-options', 'pareto', ('source',), 1, False),
    ('choice', 'thinker-compare-options', 'select', ('frontier',), 1, False),
    ('binding', 'thinker-check-universal', 'bind', ('region',), 1, False),
    ('method', 'thinker-check-universal', 'applicability', ('binding',), 1, False),
    ('universal', 'thinker-check-universal', 'affine_bound', ('method',), 2, False),
)

MEANINGS = {
    'source': 'The declared input identity and provenance checks succeeded.',
    'region': 'The specified intersection of closed rational intervals is nonempty.',
    'frontier': 'The nondominated rows of the supplied complete metric table have been computed.',
    'choice': 'Exactly one reported row survives the declared selection rule.',
    'binding': 'A model, arithmetic, coordinate list and postcondition are bound to this exact region.',
    'method': 'An available checker supports this bound model, arithmetic and postcondition.',
    'universal': 'Every real input in the specified nonempty region satisfies the bound postcondition.',
}

QUESTIONS = {
    'source': 'Are these structured inputs bound to the declared source?',
    'region': 'Can any input satisfy these domain and precondition constraints?',
    'frontier': 'Which reported options are not dominated on the declared metrics?',
    'choice': 'Does the supplied policy determine exactly one acceptable option?',
    'binding': 'Do we have the exact model, property and arithmetic for this region?',
    'method': 'Is an applicable checker available for these bound objects?',
    'universal': 'Does every admissible real input satisfy the bound postcondition?',
}

GOALS = {
    'select': ('Select a unique reported option under the supplied policy.', ((Literal('choice'),),)),
    'nonempty': ('Decide whether the specified input region is nonempty.',
                 ((Literal('region'),), (Literal('region', False),))),
    'verify': ('Decide the universal property on a nonempty region for the bound model.',
               ((Literal('region'), Literal('universal')),
                (Literal('region'), Literal('universal', False)))),
}


def region_identity(data, property_id):
    return digest(dict(domain=data['domain'], region=data['properties'][property_id],
                       anchor_x=data['anchor_x']))


def check_region(data, property_id):
    """Reject unsupported modifiers instead of silently weakening a predicate."""
    region = data['properties'][property_id]
    require(set(region) == {'bounds'} and isinstance(region['bounds'], list), 'Unsupported region representation')
    for rule in region['bounds']:
        require(set(rule) <= {'field', 'lower', 'upper'} and 'field' in rule
                and bool({'lower', 'upper'} & set(rule)), 'Unsupported interval constraint')
    return interval_check(data['domain'], {property_id: region}, data['anchor_x'])[property_id]


def choose_options(rows, directions, frontier, policy):
    """An explicit policy may filter/rank the frontier, but cannot break a tie by ID."""
    by_id = {r['id']: r for r in rows}
    require(set(frontier) <= set(by_id), 'Unknown frontier member')
    limits, priority = {}, []
    if policy is not None:
        require(set(policy) <= {'limits', 'priority'}, 'Unknown selection policy field')
        limits, priority = policy.get('limits', {}), policy.get('priority', [])
        require(set(limits) <= set(directions) and set(priority) <= set(directions), 'Unknown policy metric')
        require(len(priority) == len(set(priority)), 'Repeated priority metric')
        # Monotone acceptance is necessary to filter a Pareto frontier safely.
        for metric, bound in limits.items():
            key = 'max' if directions[metric] == 'min' else 'min'
            require(set(bound) == {key}, 'Acceptance limit conflicts with metric direction')
            F(bound[key])
    survivors = []
    for ident in frontier:
        row = by_id[ident]
        if all(F(row[k]) <= F(v['max']) if 'max' in v else F(row[k]) >= F(v['min'])
               for k, v in limits.items()):
            survivors.append(ident)
    for metric in priority:
        if not survivors:
            break
        best = (min if directions[metric] == 'min' else max)(F(by_id[i][metric]) for i in survivors)
        survivors = [i for i in survivors if F(by_id[i][metric]) == best]
    return dict(candidates=sorted(survivors), selected=survivors[0] if len(survivors) == 1 else None,
                reason='unique' if len(survivors) == 1 else 'no-acceptable-row' if not survivors else 'unresolved-tradeoff',
                policy=policy, scope='Selection among the reported rows, conditional on this explicit policy; no universal network guarantee.')


def metric_frontier(rows, directions):
    require(directions and all(d in ('min', 'max') for d in directions.values()), 'Invalid metric directions')
    require(len({r['id'] for r in rows}) == len(rows), 'Duplicate row identity')
    values = {r['id']: tuple(F(r[k]) * (1 if d == 'max' else -1) for k, d in directions.items()) for r in rows}
    dominates = {a: sorted(b for b, bv in values.items() if b != a and
                 all(x >= y for x, y in zip(bv, av)) and any(x > y for x, y in zip(bv, av)))
                 for a, av in values.items()}
    return dict(frontier=sorted(a for a in values if not dominates[a]), dominated_by=dominates)


def binding_check(data, property_id):
    b = data.get('binding')
    if b is None:
        return dict(bound=False, missing=['model', 'exact postcondition', 'arithmetic and coordinate binding'])
    needed = ('model', 'postcondition', 'arithmetic', 'coordinates', 'region_sha256')
    missing = [k for k in needed if not b.get(k)]
    if missing:
        return dict(bound=False, missing=missing)
    require(b['region_sha256'] == region_identity(data, property_id), 'Model/property binding refers to a different region')
    require(len(b['coordinates']) == len(set(b['coordinates'])) and set(b['coordinates']) == set(data['domain']), 'Coordinate binding mismatch')
    require(isinstance(b['model'], dict) and isinstance(b['postcondition'], dict), 'Malformed model or postcondition')
    return dict(bound=True, binding_sha256=digest(b), missing=[],
                scope='Identity of the declared structured objects; their correspondence to external code is a host obligation.')


def applicable(binding):
    """No generic certificate JSON is accepted as proof."""
    if (binding['arithmetic'] != 'exact-real' or binding['model'].get('kind') != 'affine'
            or binding['postcondition'].get('kind') != 'output-upper-bound'):
        return dict(supported=False, missing=['checker for this model/arithmetic/postcondition combination'])
    require(set(binding['model']) == {'kind', 'coefficients', 'bias'}, 'Malformed affine model')
    require(set(binding['model']['coefficients']) == set(binding['coordinates']), 'Affine coefficients do not match inputs')
    require(set(binding['postcondition']) == {'kind', 'bound'}, 'Malformed output bound')
    for v in list(binding['model']['coefficients'].values()) + [binding['model']['bias'], binding['postcondition']['bound']]:
        F(v)
    return dict(supported=True, checker='rational-affine-box-maximum-v1', missing=[])


def affine_bound(binding, region):
    require(region['nonempty'] and applicable(binding)['supported'], 'Unsupported or empty universal query')
    model = binding['model']; point = {}
    for name in binding['coordinates']:
        lo, hi = map(F, region['bounds'][name])
        point[name] = hi if F(model['coefficients'][name]) >= 0 else lo
    maximum = F(model['bias']) + sum(F(model['coefficients'][k]) * v for k, v in point.items())
    limit = F(binding['postcondition']['bound'])
    return dict(holds=maximum <= limit, maximum=str(maximum), bound=str(limit),
                extremizer={k: str(v) for k, v in point.items()},
                counterexample=None if maximum <= limit else {k: str(v) for k, v in point.items()},
                justification='On a closed box an affine function is maximized at the sign-selected endpoint of each coordinate.',
                scope='Exact rational calculation about this real affine model. No Lean check, float32 guarantee or original neural-network proof.')


class GoalAnalysisAdapter:
    def __init__(self, run, source_validator):
        self.run = Path(run).resolve()
        self.path = self.run / 'artifacts/request.json'
        self.request = json.loads(self.path.read_text()); self.request_hash = sha(self.path)
        self.source_validator = source_validator
        require(self.request['goal']['kind'] in GOALS, 'Unsupported goal kind')
        self.property_id = self.request['goal']['property']
        require(self.property_id in self.request['data']['properties'], 'Unknown requested property')

    def records(self, g):
        require(sha(self.path) == self.request_hash, 'Request changed during execution')
        node = next(n for n in g['nodes'] if n['id'] == 'goal-input')
        require(node['request'] == self.request, 'Changed graph input')
        rows = [n for n in g['nodes'] if 'goal_check' in n]
        require(len({n['goal_check']['kind'] for n in rows}) == len(rows), 'Duplicate check')
        return {n['goal_check']['kind']: n for n in rows}

    def snapshot(self, g):
        records = self.records(g); facts = []; operations = []
        for kind, skill, operation, deps, cost, control in METHODS:
            n = records.get(kind); truth = n['goal_check']['truth'] if n else None
            facts.append(Fact(kind, dict(meaning=MEANINGS[kind], request=digest(self.request)),
                              (n['id'],) if truth is True else (), (n['id'],) if truth is False else (), control))
            operations.append(Operation('check:' + kind, MEANINGS[kind], skill, operation,
                ('Q-' + kind,), 'goal-checks', dict(kind=kind, request=digest(self.request)),
                tuple(Literal(d) for d in deps), (kind,), (), 'check', cost,
                'Discharge this specific dependency if it is relevant to the current goal.',
                'Recompute from bound inputs and check polarity, witnesses and graph effects.',
                dict(progress='Supported scoped calculation.', negative_result='Supported negative judgment.',
                     inconclusive='Missing data leaves the fact open.', tool_failure='No scientific conclusion.')))
        criteria, goal = GOALS[self.request['goal']['kind']]
        return Study('goal-analysis:' + digest(self.request), criteria, goal, tuple(facts), tuple(operations))

    def compute(self, kind, g):
        self.records(g)
        source = self.source_validator(self.request, self.run)  # Rechecked at every step.
        d = self.request['data']; prop = self.property_id
        if kind == 'source': return True, source
        if kind == 'region':
            row = check_region(d, prop)
            return row['nonempty'], row
        if kind == 'frontier':
            rows = [r for r in d['rows'] if r['group'] == prop]
            if not rows or any(k not in r for r in rows for k in d['metric_directions']):
                return None, dict(missing=['complete metric rows for the requested property'])
            return True, metric_frontier(rows, d['metric_directions'])
        if kind == 'choice':
            rows = [r for r in d['rows'] if r['group'] == prop]
            value = choose_options(rows, d['metric_directions'], self.compute('frontier', g)[1]['frontier'], self.request['goal'].get('policy'))
            return value['selected'] is not None, value
        if kind == 'binding':
            value = binding_check(d, prop); return value['bound'], value
        if kind == 'method':
            value = applicable(d['binding']); return value['supported'], value
        if kind == 'universal':
            value = affine_bound(d['binding'], self.compute('region', g)[1]); return value['holds'], value
        raise ValueError('Unknown check')

    def result(self, kind, truth, value, ev):
        nodes = [ev]; inferences = []; updates = []; relations = []
        if truth is not None:
            ident = 'goal-result-' + kind
            nodes.append(dict(id=ident, kind='claim', context='C0', origin='Executed reusable check',
                title=('Established: ' if truth else 'Negative result: ') + MEANINGS[kind],
                content=json.dumps(value, sort_keys=True), status='derived', evidence_ids=[ev['id']],
                goal_check=dict(kind=kind, truth=truth, value=value)))
            deps = next(m[3] for m in METHODS if m[0] == kind)
            inferences.append(dict(id='goal-inference-' + kind, premise_mode='all',
                premises=['goal-input'] + ['goal-result-' + d for d in deps], conclusions=[ident],
                evidence_ids=[ev['id']], rule='Execute the declared check under the retained input interpretation; retain exactly its scoped polarity.'))
            updates.append(dict(id='Q-' + kind, reason='Executed check with explicit scope.',
                changes=dict(answer_status='answered_yes' if truth else 'answered_no', answer_ids=[ident])))
            goal = self.request['goal']['kind']
            if (goal == 'nonempty' and kind == 'region') or (goal == 'select' and kind == 'choice' and truth) or (goal == 'verify' and kind == 'universal'):
                updates.append(dict(id='Q0', reason='The declared answer contract is fulfilled for this input and policy.',
                    changes=dict(answer_status='answered' if goal == 'select' else 'answered_yes' if truth else 'answered_no', answer_ids=[ident])))
        if truth is not True:
            from .store import graph
            # Missing information is retained as work, not turned into false scientific evidence.
            meaning = ('Clarify the intended nonempty domain before nonvacuous verification.' if kind == 'region' else
                       'Supply an acceptable policy, additional options or revised thresholds; no row is silently preferred.' if kind == 'choice' else
                       'Inspect the checked violating input; any repair would create a new model and obligation.' if kind == 'universal' else
                       'Supply the missing input or an applicable checked procedure: ' + ', '.join(value.get('missing', [])))
            q = graph.question('next-' + kind, meaning, purpose='Resolve the specific obstruction exposed by this check.')
            q.update(origin='Declared follow-up template activated by a check outcome.', answer_contract='Provide the missing evidence or make an explicit new problem version.',
                     interest=dict(level='high', reason='This check exposed an unresolved decision or evidence requirement.', revisit_when='New input, policy or a supported method is supplied.'))
            nodes.append(q)
            relations.append(dict(id='opens-' + kind, source='goal-result-' + kind if truth is not None else ev['id'], type='opens', target=q['id'], reason=meaning))
        outcome = 'inconclusive' if truth is None else 'progress' if truth else 'negative_result'
        return Result(outcome, MEANINGS[kind], dict(add_nodes=nodes, add_inferences=inferences,
                      update_questions=updates, add_relations=relations), [ev['id']])

    def evidence(self, path, kind):
        path = path.resolve()
        require(path.is_relative_to(self.run), 'Evidence is outside the run')
        return dict(id='goal-evidence-' + kind, kind='evidence', context='C0', origin='Executed reusable skill',
            title='Evidence for ' + kind, content='Scoped result, input identity and recomputable evidence.', evidence_kind='derivation',
            locator=str(path.relative_to(self.run)), artifact=dict(path=str(path.relative_to(self.run)), sha256=sha(path)))

    def execute(self, view, op, skill, workspace):
        truth, value = self.compute(op.inputs['kind'], view.graph); path = workspace / 'check.json'
        path.write_text(json.dumps(dict(request=digest(self.request), kind=op.inputs['kind'], truth=truth, value=value), sort_keys=True, indent=2) + '\n')
        return self.result(op.inputs['kind'], truth, value, self.evidence(path, op.inputs['kind']))

    def validate(self, view, op, result):
        require(op in self.snapshot(view.graph).operations, 'Unbound operation')
        evs = [n for n in result.delta.get('add_nodes', []) if n['kind'] == 'evidence']
        require(len(evs) == 1, 'Missing or extra evidence')
        path = (self.run / evs[0]['artifact']['path']).resolve()
        require(path.is_relative_to(self.run) and path.is_file(), 'Invalid evidence path')
        truth, value = self.compute(op.inputs['kind'], view.graph)
        require(json.loads(path.read_text()) == dict(request=digest(self.request), kind=op.inputs['kind'], truth=truth, value=value), 'Changed check result')
        require(result == self.result(op.inputs['kind'], truth, value, self.evidence(path, op.inputs['kind'])), 'Unsupported graph conclusion')

    def registry(self):
        registry = Registry()
        registry.register('goal-checks', Handler(tuple((m[1], m[2]) for m in METHODS), self.execute, self.validate))
        return registry
