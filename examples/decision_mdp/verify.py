"""Reproducible exact evaluation plus actual shared-engine runs on all 8 values."""
import argparse
from fractions import Fraction
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from thinker.mdp import FiniteHorizonPlanner
from thinker.store import read_graph
from examples.decision_mdp.model import INITIAL, Parameters, State, build_model
from examples.decision_mdp.study import Adapter, execute, params_data, seed, write_json


CASES = (
    ('baseline', Parameters(), 2),
    ('one-step', Parameters(), 1),
    ('costly-setup', Parameters(setup_cost=3), 2),
    ('unreliable-read', Parameters(success=Fraction(1, 2)), 2),
    ('three-steps', Parameters(), 3),
    ('retry-possible', Parameters(success=Fraction(9, 10)), 3),
    ('stop-is-better', Parameters(9, 9, 9), 2),
)


def evaluate(params, horizon, myopic=False):
    """Enumerate hidden worlds and independent success tapes, not MDP edges.

    The policy uses the DP solver, but observations, costs, final loss and their
    distribution are recomputed here without calling the kernel/transition
    functions. This checks policy value, not by itself Bellman optimality.
    """
    planner = FiniteHorizonPlanner(build_model(params))
    mean_return = mean_loss = mean_cost = complete = mass = Fraction(0)
    for hidden in range(8):
        for tape in product((False, True), repeat=horizon):
            probability = Fraction(1, 8)
            for success in tape:
                probability *= params.success if success else 1 - params.success
            if probability == 0:
                continue
            mass += probability
            candidates, calibrated, cost = tuple(range(8)), False, 0
            for step in range(horizon):
                state = State(candidates, calibrated)
                decision = planner.decide(state, 1 if myopic else horizon - step)
                if decision.action is None:
                    break
                if decision.action == 'calibrate':
                    calibrated = True
                    cost += params.setup_cost
                elif decision.action == 'read':
                    assert calibrated
                    cost += params.read_cost
                    if tape[step]:
                        candidates = (hidden,)
                else:
                    bit = int(decision.action.split(':')[1])
                    cost += params.bit_cost
                    candidates = tuple(x for x in candidates if (x >> bit) % 2 == (hidden >> bit) % 2)
                assert hidden in candidates
            loss = len(candidates) - 1
            mean_return += probability * (7 - loss - cost)
            mean_cost += probability * cost
            mean_loss += probability * loss
            complete += probability * (loss == 0)
    assert mass == 1
    result = dict(expected_return=str(mean_return), expected_final_loss=str(mean_loss), expected_cost=str(mean_cost),
        completion_probability=str(complete), first_action=planner.decide(INITIAL, 1 if myopic else horizon).action)
    if not myopic:
        assert mean_return == planner.decide(INITIAL, horizon).value
    return result


def verify(out):
    out = Path(out).resolve()
    if out.exists() and any(out.iterdir()):
        raise ValueError('Use a fresh output directory')
    out.mkdir(parents=True, exist_ok=True)
    cases, runs = [], []
    for name, params, horizon in CASES:
        row = dict(case=name, parameters=params_data(params), horizon=horizon)
        for policy in ('planned', 'myopic'):
            row[policy] = evaluate(params, horizon, policy == 'myopic')
            for hidden in range(8):
                run = seed(out / name / ('%s-%d' % (policy, hidden)), params, horizon)
                summary = execute(run, hidden, policy, 0)
                assert summary['status'] in ('complete', 'partial'), summary
                assert summary['telescoping_check'] and summary['simulation_audit']['retained']
                assert (summary['status'] == 'complete') == (summary['final_loss'] == 0)
                Adapter(run).records(read_graph(run))
                runs.append(dict(path=str(run.relative_to(out)), summary=summary))
        cases.append(row)
    # Seed 22 makes the first full read fail and the next succeed in this model.
    run = seed(out / 'observed-failure', Parameters(success=Fraction(9, 10)), 3)
    summary = execute(run, hidden=5, seed_value=22)
    _, records = Adapter(run).records(read_graph(run))
    assert summary['actions'] == ['calibrate', 'read', 'read']
    assert [r['observation'] for r in records] == ['ready', 'failure', 'value:5']
    assert summary['status'] == 'complete' and summary['telescoping_check']
    runs.append(dict(path='observed-failure', summary=summary))
    source_paths = [ROOT / p for p in (
        'thinker/mdp.py', 'thinker/mdp_research.py', 'thinker/research.py', 'thinker/contracts.py',
        'thinker/engine.py', 'thinker/store.py', '.agents/skills/thinker/scripts/graph.py',
        'examples/decision_mdp/model.py', 'examples/decision_mdp/study.py', 'examples/decision_mdp/verify.py',
        'tests/test_decision_mdp.py')]
    sources = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in source_paths}
    artifacts = {str(p.relative_to(out)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in sorted(out.rglob('*')) if p.is_file()}
    report = dict(schema_version=1, cases=cases, runs=runs, checked_runs=len(runs),
        sources_sha256=sources, artifacts_sha256=artifacts,
        scope='Exact finite-model experiment and execution checks. No new Lean proof, learned reward, or autonomous action discovery.')
    write_json(out / 'verification.json', report)
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    report = verify(args.out)
    print(json.dumps(dict(checked_runs=report['checked_runs'], cases=report['cases'], report=str(args.out / 'verification.json')), indent=2))


if __name__ == '__main__':
    main()
