"""Finite fixed-policy models; exact candidates for an independent Lean check.

Logical possibility is supplied separately from probabilistic belief. The
compiler and Gaussian elimination propose witnesses for independent Lean checks.
Each version-2 export carries its primitive source model for translation validation.
"""
from fractions import Fraction as F
from copy import deepcopy

from .research import digest, require
from .sequence_value import validate, parse_policy, update
from .step_value import rational


def validate_target(problem, target):
    worlds, _, _, experiments, models, _ = validate(problem)
    require(bool(models), 'A probability model is required')
    require(isinstance(target, dict) and set(target) == {'meaning', 'answer_by_world', 'possible'},
            'Declare target meaning, answer_by_world and logical possibility separately')
    require(isinstance(target['meaning'], str) and bool(target['meaning'].strip()), 'Missing target meaning')
    require(set(target['answer_by_world']) == set(worlds) and
            all(isinstance(x, str) and x for x in target['answer_by_world'].values()), 'Invalid target labels')
    require(set(target['possible']) == set(models), 'Logical support must cover every model')
    for m, model in models.items():
        support = target['possible'][m]
        require(set(support) == set(experiments), 'Logical support must cover every experiment')
        for q, spec in experiments.items():
            require(set(support[q]) == set(worlds), 'Logical support must cover every world')
            for w in worlds:
                zs = support[q][w]
                require(isinstance(zs, list) and len(zs) == len(set(zs)) and bool(zs)
                        and set(zs) <= set(spec['outcomes']), 'Invalid logical outcome set')
                require(all(p == 0 or z in zs for z, p in model['likelihood'][q][w].items()),
                        'Positive probability cannot be declared logically impossible')


def compile_policy(problem, policy, target):
    """One rational chain per fixed model; never mix models between branches.

    Histories with zero probability in a model are omitted from that chain.
    Logical candidates still include prior-zero worlds and other models.
    Terminal policy states self-loop, including unresolved ones.
    """
    validate_target(problem, target)
    parse_policy(problem, policy)
    worlds, _, _, experiments, models, _ = validate(problem)
    nodes = []

    def walk(node, history):
        index = len(nodes)
        candidates = [(m, w) for m in models for w in worlds
                      if all(h['outcome'] in target['possible'][m][h['experiment']][w] for h in history)]
        answers = sorted({target['answer_by_world'][w] for _, w in candidates})
        current = dict(id=index, history=deepcopy(history), continuation=deepcopy(node),
            terminal=node['kind'] == 'answer', resolved=len(answers) == 1,
            target_answers=answers, logical_candidates=[list(p) for p in candidates],
            remaining_budget=update(problem, history)['remaining_budget'],
            belief=update(problem, history), children={})
        nodes.append(current)
        if not current['terminal']:
            q = node['experiment']
            for z, child in node['branches'].items():
                current['children'][z] = walk(child, history + [dict(experiment=q, outcome=z)])
        return index

    walk(policy, [])
    chains = {}
    for m in models:
        retained = [s for s in nodes if m in update(problem, s['history'])['retained']]
        lookup = {s['id']: i for i, s in enumerate(retained)}
        n = len(retained); matrix = [[F(0) for _ in range(n)] for _ in range(n)]
        costs = []
        for i, s in enumerate(retained):
            if s['terminal']:
                matrix[i][i] = F(1); costs.append('0'); continue
            q = s['continuation']['experiment']; costs.append(str(experiments[q]['cost']))
            posterior = update(problem, s['history'])['retained'][m]['posterior']
            for z, child in s['children'].items():
                p = sum(F(posterior[w]) * models[m]['likelihood'][q][w][z] for w in worlds)
                if p: matrix[i][lookup[child]] += p
        chains[m] = dict(model=m, states=retained, start=0,
            transition=[[str(x) for x in row] for row in matrix], cost=costs,
            finished=[s['terminal'] for s in retained], resolved=[s['resolved'] for s in retained])
        validate_chain(chains[m])
    return dict(version=2, input_sha256=digest(dict(problem=problem, policy=policy, target=target)),
        source_problem=deepcopy(problem),
        target=deepcopy(target), policy=deepcopy(policy), chains=chains,
        scope='Fixed supplied models and committed policy. Exact target determination is distinct from a terminal recommendation.')


def validate_chain(chain):
    n = len(chain['states']); k = [[rational(x) for x in row] for row in chain['transition']]
    require(0 < n <= 64 and type(chain['start']) is int and 0 <= chain['start'] < n, 'Invalid finite state space')
    require(len(k) == n and all(len(row) == n and all(x >= 0 for x in row) and sum(row) == 1 for row in k),
            'Transition must be a nonnegative stochastic matrix')
    for name in ('finished', 'resolved'):
        good = chain[name]
        require(len(good) == n and all(type(x) is bool for x in good), 'Invalid goal predicate')
        require(all(not good[s] or good[t] or k[s][t] == 0 for s in range(n) for t in range(n)),
                'Goal must be absorbing')
    require(len(chain['cost']) == n and all(rational(c) >= 0 for c in chain['cost']), 'Invalid cost')
    return k


def solve(matrix, rhs):
    """Exact elimination proposes a witness; singularity alone proves nothing."""
    a = [list(map(F, row)) + [F(b)] for row, b in zip(matrix, rhs)]; n = len(a)
    for c in range(n):
        pivot = next((r for r in range(c, n) if a[r][c]), None)
        if pivot is None: return None
        a[c], a[pivot] = a[pivot], a[c]
        d = a[c][c]; a[c] = [x / d for x in a[c]]
        for r in range(n):
            if r != c:
                d = a[r][c]; a[r] = [x - d*y for x, y in zip(a[r], a[c])]
    return [row[-1] for row in a]


def analyze(chain, goal, horizon=2):
    require(goal in ('finished', 'resolved'), 'Choose session completion or question resolution')
    require(type(horizon) is int and 0 <= horizon <= 100, 'Invalid tail horizon')
    k = validate_chain(chain); n = len(k); good = chain[goal]; start = chain['start']
    reaching = {s for s in range(n) if good[s]}
    while True:
        new = reaching | {s for s in range(n) if any(k[s][t] > 0 for t in reaching)}
        if new == reaching: break
        reaching = new
    bad = [s not in reaching for s in range(n)]
    a = [[F(s == t) - (0 if good[s] else k[s][t]) for t in range(n)] for s in range(n)]
    f = solve(a, [int(not g) for g in good]) if not any(bad) else None
    if f is not None:
        require(all(x >= 0 for x in f) and all(f[s] == (0 if good[s] else 1 + sum(k[s][t]*f[t] for t in range(n))) for s in range(n)), 'Candidate failed exact equations')
    survival = [F(not g) for g in good]
    for _ in range(horizon):
        survival = [F(0) if good[s] else sum(k[s][t]*survival[t] for t in range(n)) for s in range(n)]
    return dict(goal=goal, finite_mean=[str(x) for x in f] if f is not None else None,
        closed_bad=bad, initial_in_closed_bad=bad[start], horizon=horizon,
        survival=[str(x) for x in survival], initial_survival=str(survival[start]),
        expected_steps=str(f[start]) if f is not None else 'infinite' if bad[start] else 'not_certified',
        interpretation='Fixed-policy model certificate; a closed bad set refutes reachability only from its members. No claim about every policy.')


def projection_check(chain, labels):
    """Check a supplied fixed-policy view, including continuation and costs.

    Reports each obligation separately: a policy-factor failure alone is not
    evidence that the per-action kernels violate stochastic bisimulation.
    """
    k = validate_chain(chain); n = len(k)
    require(len(labels) == n and all(isinstance(x, str) for x in labels), 'Invalid projection labels')
    failures = []
    for s in range(n):
        for t in range(s+1, n):
            if labels[s] != labels[t]: continue
            for name in ('finished', 'resolved', 'cost'):
                if chain[name][s] != chain[name][t]: failures.append(dict(kind=name, states=[s,t]))
            def action(i):
                node = chain['states'][i]['continuation']
                return (node['kind'], node.get('experiment', node.get('answer')))
            if action(s) != action(t): failures.append(dict(kind='policy_factor', states=[s,t]))
            for label in sorted(set(labels)):
                mass = lambda i: sum(k[i][j] for j in range(n) if labels[j] == label)
                if mass(s) != mass(t): failures.append(dict(kind='fiber_mass', states=[s,t], fiber=label))
    return dict(accepted=not failures, failures=failures)


def posterior_budget_view(chain):
    """A proposed view, not an automatically sufficient statistic for policy."""
    return [digest(dict(posterior={m:r['posterior'] for m,r in s['belief']['retained'].items()},
                        budget=s['remaining_budget'])) for s in chain['states']]
