"""c17 tables for the generic acquisition problem; no selected sensor supplied."""
from fractions import Fraction
from thinker.acquisition import AcquisitionProblem, AcquisitionPlanner, StagedAcquisitionPlanner
from . import probe
from .observations import catalogue, fault_tuple


def config(policy='joint', budget=5, horizon=5, available=None, costs=None, reading_cost=1):
    bench, signatures, _ = probe.load()
    wires = sorted(w for w, _, _ in bench[2] if w not in bench[1])
    if policy not in ('joint', 'staged') or type(budget) is not int or budget < 0 or type(horizon) is not int or not 0 <= horizon <= 8 or type(reading_cost) is not int or reading_cost <= 0:
        raise ValueError('Invalid policy, total budget or action horizon')
    costs = {w: 1 for w in wires} if costs is None else costs
    if set(costs) != set(wires) or any(type(c) is not int or c < 0 for c in costs.values()):
        raise ValueError('Need nonnegative integer installation costs for every internal wire')
    return dict(policy=policy, budget=budget, horizon=horizon, available=wires if available is None else sorted(available),
                costs=costs, hypotheses=sorted(signatures), reading_cost=reading_cost,
                prior={h: str(Fraction(1, len(signatures))) for h in sorted(signatures)},
                objective='Maximize probability of a physical singleton, then minimize expected installation plus reading cost.',
                access='Declared exact non-invasive internal simulator probes; fixed fault, persistent access, no observation from installation.',
                measurement='A test reads primary outputs only; a probe reads all installed internal sensors only. Each reading has the declared reading_cost.',
                timing='Each individual installation or reading consumes one action step; report and bookkeeping are outside the physical-action horizon.')


def problem(bench, reference, contract, use_reference=False):
    evaluator = None
    if use_reference:
        def evaluator(h, v, wires):
            fault = fault_tuple(h)
            fault = None if fault is None else ('N' + fault[0], fault[1])
            return probe.recursive((reference[0], tuple('N' + w for w in wires), reference[2]), v, fault)
    p = catalogue(bench, contract['hypotheses'], contract['available'], contract['costs'], contract['budget'], evaluator)
    baseline = {''.join(map(str, vector)): {h: ''.join(map(str, p.baseline[h][i])) for h in p.hypotheses}
                for i, vector in enumerate(probe.VECTORS)}
    return AcquisitionProblem(baseline, p.sensors, {h: Fraction(v) for h, v in contract['prior'].items()},
                              contract['budget'], contract['reading_cost'])


def policy(p, name):
    if name == 'joint':
        return AcquisitionPlanner(p)
    if name == 'staged':
        return StagedAcquisitionPlanner(p)
    raise ValueError('Unknown policy')


def checked_problem(contract):
    bench, _, _ = probe.load()
    reference = probe.parse_verilog((probe.HERE/'sources/c17.v').read_text())
    return problem(bench, reference, contract, use_reference=True)
