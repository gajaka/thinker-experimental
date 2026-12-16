"""Exact finite observation design. No circuit names, hidden truth or LLM calls.

The supplied catalogue bounds the search. A negative result is relative to that
catalogue, availability and budget. Set selection is exponential and explicitly
limited; this is a small-model reference procedure, not a scalable optimizer.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


@dataclass(frozen=True)
class Sensor:
    name: str
    cost: Fraction
    available: bool
    # Each query maps EVERY declared hypothesis to a deterministic outcome.
    queries: dict


@dataclass(frozen=True)
class ObservationProblem:
    hypotheses: tuple
    baseline: dict
    sensors: tuple
    budget: Fraction


def powerset(items):
    return (s for n in range(len(items) + 1) for s in combinations(items, n))


def validate_problem(p):
    hs = p.hypotheses
    if not hs or len(set(hs)) != len(hs) or not all(isinstance(h, str) and h for h in hs):
        raise ValueError('Need distinct named hypotheses')
    if set(p.baseline) != set(hs) or len({len(v) for v in p.baseline.values()}) != 1:
        raise ValueError('Baseline must cover every hypothesis at equal observation dimension')
    if len(p.sensors) > 16:
        raise ValueError('Reference design search supports at most 16 sensors')
    if len({s.name for s in p.sensors}) != len(p.sensors):
        raise ValueError('Duplicate sensor')
    if not isinstance(p.budget, (int, Fraction)) or p.budget < 0:
        raise ValueError('Budget must be an exact nonnegative number')
    for s in p.sensors:
        if not s.name or not isinstance(s.cost, (int, Fraction)) or s.cost < 0 or type(s.available) is not bool:
            raise ValueError('Invalid sensor contract')
        if any(not q or set(row) != set(hs) for q, row in s.queries.items()):
            raise ValueError('Queries must predict every hypothesis')


def design_observations(p):
    """Choose least installation cost, then count, then ID, for full separation.

    Whole-catalogue distinguishability is not a promise to finish within any
    particular measurement horizon. Execution is a separate obligation.
    """
    validate_problem(p)
    hs = tuple(sorted(p.hypotheses))
    unresolved = tuple((a, b) for a, b in combinations(hs, 2) if p.baseline[a] == p.baseline[b])
    sensors = sorted(p.sensors, key=lambda s: s.name)
    coverage, records = {}, []
    for s in sensors:
        witnesses = []
        for a, b in unresolved:
            for query, outcomes in sorted(s.queries.items()):
                if outcomes[a] != outcomes[b]:
                    witnesses.append(dict(pair=[a, b], query=query, outcomes=[outcomes[a], outcomes[b]]))
                    break
        coverage[s.name] = {tuple(w['pair']) for w in witnesses}
        records.append(dict(sensor=s.name, cost=str(s.cost), available=s.available, witnesses=witnesses,
                            separated_pairs=len(witnesses)))
    rows, viable = [], []
    for subset in powerset(sensors):
        names = [s.name for s in subset]
        covered = set().union(*(coverage[s.name] for s in subset))
        missing = [list(pair) for pair in unresolved if pair not in covered]
        cost = sum((s.cost for s in subset), Fraction(0))
        available = all(s.available for s in subset)
        feasible = not missing and available and cost <= p.budget
        row = dict(sensors=names, cost=str(cost), available=available, within_budget=cost <= p.budget,
                   unresolved_pairs=missing, separates_all=not missing, feasible=feasible)
        rows.append(row)
        if feasible:
            viable.append(row)
    selected = min(viable, key=lambda r: (Fraction(r['cost']), len(r['sensors']), r['sensors'])) if viable else None
    if selected is not None:
        status = 'already_distinguishable' if not unresolved else 'feasible'
    elif any(r['separates_all'] and r['available'] for r in rows):
        status = 'installation_budget_limit'
    elif any(r['separates_all'] for r in rows):
        status = 'required_access_unavailable'
    else:
        status = 'catalogue_insufficient'
    return dict(hypotheses=list(hs), unresolved_pairs=[list(p) for p in unresolved], budget=str(p.budget),
                candidates=records, alternatives=rows, selected=selected, status=status,
                objective='Full separation, then minimum installation cost, sensor count and identifier.',
                scope='Exact finite deterministic predictions; no actual observation or hardware access is inferred.')


def check_design(p, report):
    """Rebuild the report, then check its optimum using joint signatures.

    The second calculation does not use the generator's pair-coverage sets.
    Domain callers must separately check the prediction table against sources.
    """
    if report != design_observations(p):
        raise ValueError('Changed design evidence or candidate search')
    possible = []
    for subset in powerset(tuple(sorted(p.sensors, key=lambda s: s.name))):
        cost = sum((s.cost for s in subset), Fraction(0))
        if cost > p.budget or not all(s.available for s in subset):
            continue
        signatures = [tuple(p.baseline[h]) + tuple(row[h] for s in subset for _, row in sorted(s.queries.items()))
                      for h in p.hypotheses]
        if all(signatures[i] != signatures[j] for i, j in combinations(range(len(signatures)), 2)):
            possible.append((cost, len(subset), [s.name for s in subset]))
    optimum = min(possible) if possible else None
    selected = report['selected']
    actual = None if selected is None else (Fraction(selected['cost']), len(selected['sensors']), selected['sensors'])
    if actual != optimum:
        raise ValueError('Pair-cover and joint-signature optima disagree')
