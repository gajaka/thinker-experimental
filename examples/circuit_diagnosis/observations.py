"""Generate a finite sensor catalogue from NAND topology, not successful wires."""
from fractions import Fraction
from itertools import product
from thinker.observation_design import ObservationProblem, Sensor
from thinker.mdp import Action, FiniteMDP, Outcome


def signals(circuit, vector, fault=None):
    inputs, outputs, gates = circuit
    if len(vector) != len(inputs) or any(type(v) is not int or v not in (0, 1) for v in vector):
        raise ValueError('Invalid Boolean input vector')
    values = dict(zip(inputs, vector))
    for out, a, b in gates:
        if out in values or a not in values or b not in values:
            raise ValueError('Invalid topological NAND netlist')
        values[out] = fault[1] if fault and fault[0] == out else 1 - (values[a] & values[b])
    if not set(outputs) <= set(values) or (fault and (fault[0] not in {g[0] for g in gates} or fault[1] not in (0, 1))):
        raise ValueError('Unknown output or invalid gate-output fault')
    return values


def fault_tuple(name):
    return None if name == 'healthy' else (name.split('/')[0], int(name[-1]))


def catalogue(circuit, hypotheses, available, costs, budget, evaluator=None):
    inputs, outputs, gates = circuit
    internal = tuple(sorted(out for out, _, _ in gates if out not in outputs))
    if set(costs) != set(internal) or not set(available) <= set(internal):
        raise ValueError('Access and cost contracts must match topology')
    vectors = tuple(product((0, 1), repeat=len(inputs)))
    evaluate = evaluator or (lambda h, v, wires: tuple(signals(circuit, v, fault_tuple(h))[w] for w in wires))
    baseline = {h: tuple(evaluate(h, v, outputs) for v in vectors) for h in hypotheses}
    sensors = tuple(Sensor(w, Fraction(costs[w]), w in available,
        {''.join(map(str, v)): {h: evaluate(h, v, (w,))[0] for h in hypotheses} for v in vectors}) for w in internal)
    return ObservationProblem(tuple(hypotheses), baseline, sensors, Fraction(budget))


def measurement_model(problem, selected):
    """Uniform prior, noiseless tests reading all installed sensors together."""
    sensors = tuple(s for s in problem.sensors if s.name in selected)
    if len(sensors) != len(selected) or not sensors:
        raise ValueError('Need a checked nonempty installed sensor set')
    queries = tuple(sorted(sensors[0].queries))
    if any(tuple(sorted(s.queries)) != queries for s in sensors):
        raise ValueError('Joint measurements need a shared input domain')
    predictions = {q: {h: ''.join(str(s.queries[q][h]) for s in sensors) for h in problem.hypotheses} for q in queries}
    initial = tuple(sorted(problem.hypotheses))
    losses, actions, pending = {}, {}, [initial]
    while pending:
        state = pending.pop()
        if state in losses:
            continue
        losses[state], actions[state] = len(state) - 1, {}
        for q, row in predictions.items():
            groups = {}
            for h in state:
                groups.setdefault(row[h], []).append(h)
            if len(groups) == 1:
                continue
            successors = tuple(Outcome(Fraction(len(hs), len(state)), tuple(hs), output) for output, hs in sorted(groups.items()))
            actions[state]['probe:' + q] = Action(Fraction(1), successors)
            pending.extend(o.target for o in successors)
    return FiniteMDP(losses, actions), initial, predictions
