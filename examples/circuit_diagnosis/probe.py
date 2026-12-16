"""Feasibility probe of a published circuit with the unchanged Thinker MDP solver.

The circuit is external. The restricted fault model, uniform prior, unit test
cost and horizons 1..4 are our explicit experimental choices. This invokes the
generic planner directly; it is not yet a Four Riders research-journal adapter.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from thinker.mdp import Action, FiniteMDP, FiniteHorizonPlanner, Outcome

HERE = Path(__file__).resolve().parent
VECTORS = tuple(product((0, 1), repeat=5))


def parse_bench(text):
    inputs, outputs, gates = [], [], []
    for raw in text.splitlines():
        line = raw.split('#', 1)[0].strip()
        if not line:
            continue
        port = re.fullmatch(r'(INPUT|OUTPUT)\((\w+)\)', line)
        gate = re.fullmatch(r'(\w+)\s*=\s*NAND\((\w+)\s*,\s*(\w+)\)', line)
        if port:
            (inputs if port[1] == 'INPUT' else outputs).append(port[2])
        elif gate:
            gates.append(tuple(gate.groups()))
        else:
            raise ValueError('Unsupported BENCH statement: ' + line)
    if len(inputs) != 5 or len(outputs) != 2 or len(gates) != 6:
        raise ValueError('Expected the published c17 topology')
    known = set(inputs)
    for output, a, b in gates:
        if output in known or a not in known or b not in known:
            raise ValueError('Duplicate wire or non-topological netlist')
        known.add(output)
    if not set(outputs) <= known:
        raise ValueError('Unknown output')
    return tuple(inputs), tuple(outputs), tuple(gates)


def forward(circuit, vector, fault=None):
    inputs, outputs, gates = circuit
    values = dict(zip(inputs, vector))
    for out, a, b in gates:
        values[out] = fault[1] if fault is not None and fault[0] == out else 1 - (values[a] & values[b])
    return tuple(values[x] for x in outputs)


def parse_verilog(text):
    """Parse the independent primitive-gate source, without a Verilog toolchain."""
    clean = re.sub(r'//[^\n]*', '', text)
    inputs = tuple(x.strip() for x in re.search(r'\binput\s+([^;]+);', clean)[1].split(','))
    outputs = tuple(x.strip() for x in re.search(r'\boutput\s+([^;]+);', clean)[1].split(','))
    gates = {out: (a, b) for out, a, b in re.findall(
        r'\bnand\s+\w+\s*\(\s*(\w+)\s*,\s*(\w+)\s*,\s*(\w+)\s*\)\s*;', clean)}
    if len(inputs) != 5 or len(outputs) != 2 or len(gates) != 6:
        raise ValueError('Unexpected Verilog primitive netlist')
    return inputs, outputs, gates


def recursive(circuit, vector, fault=None):
    inputs, outputs, gates = circuit
    values = dict(zip(inputs, vector))
    def wire(name):
        if fault is not None and name == fault[0]:
            return fault[1]
        if name in values:
            return values[name]
        a, b = gates[name]
        # Recursive Boolean evaluation, separate from the BENCH forward pass.
        return int(not (wire(a) and wire(b)))
    return tuple(wire(out) for out in outputs)


def fault_name(fault):
    return 'healthy' if fault is None else '%s/sa%d' % fault


def load():
    provenance = json.loads((HERE / 'sources/provenance.json').read_text())
    for source in provenance['sources']:
        assert hashlib.sha256((HERE / 'sources' / source['file']).read_bytes()).hexdigest() == source['sha256']
    bench = parse_bench((HERE / 'sources/c17.bench').read_text())
    verilog = parse_verilog((HERE / 'sources/c17.v').read_text())
    toronto = parse_bench((HERE / 'sources/c17-toronto.bench').read_text())
    faults = (None,) + tuple((gate[0], bit) for gate in bench[2] for bit in (0, 1))
    signatures = {}
    for fault in faults:
        renamed = None if fault is None else ('N' + fault[0], fault[1])
        toronto_fault = None if fault is None else (toronto[2][next(i for i, gate in enumerate(bench[2]) if gate[0] == fault[0])][0], fault[1])
        responses = []
        for vector in VECTORS:
            response = forward(bench, vector, fault)
            assert response == recursive(verilog, vector, renamed), (fault, vector, 'Verilog mismatch')
            assert response == forward(toronto, vector, toronto_fault), (fault, vector, 'Toronto mismatch')
            responses.append(response)
        signatures[fault_name(fault)] = tuple(responses)
    return bench, signatures, provenance


def build_model(signatures):
    initial = tuple(sorted(signatures))
    pending, losses, actions = [initial], {}, {}
    while pending:
        state = pending.pop()
        if state in losses:
            continue
        losses[state] = len(state) - 1
        choices = {}
        for index, vector in enumerate(VECTORS):
            groups = defaultdict(list)
            for fault in state:
                groups[signatures[fault][index]].append(fault)
            if len(groups) == 1:
                continue                  # Costly, no-information repeated tests.
            outcomes = tuple(Outcome(Fraction(len(group), len(state)), tuple(group), ''.join(map(str, output)))
                for output, group in sorted(groups.items()))
            choices['test:' + ''.join(map(str, vector))] = Action(Fraction(1), outcomes)
            pending.extend(o.target for o in outcomes)
        actions[state] = choices
    return FiniteMDP(losses, actions), initial


def evaluate(model, signatures, initial, horizon, myopic=False):
    """Actual hidden-fault traces; observations come from the checked circuit."""
    planner = FiniteHorizonPlanner(model)
    traces = []
    for actual in initial:
        state, path = initial, []
        for step in range(horizon):
            choice = planner.decide(state, 1 if myopic else horizon - step)
            if choice.action is None:
                break
            vector = tuple(map(int, choice.action.split(':')[1]))
            index = VECTORS.index(vector)
            observation = signatures[actual][index]
            successor = tuple(f for f in state if signatures[f][index] == observation)
            assert actual in successor
            path.append(dict(test=''.join(map(str, vector)), observed=''.join(map(str, observation)),
                candidates_before=list(state), candidates_after=list(successor),
                reward=len(state) - len(successor) - 1,
                expected_action_values={a: str(v) for a, v in choice.scores}))
            state = successor
        behavioral_class = tuple(f for f in initial if signatures[f] == signatures[actual])
        reward = len(initial) - len(state) - len(path)
        assert reward == sum(s['reward'] for s in path)
        traces.append(dict(actual_fault=actual, steps=path, remaining=list(state), return_value=reward,
            physical_fault_unique=len(state) == 1, observable_class_identified=state == behavioral_class))
    expected = sum((Fraction(t['return_value'], len(initial)) for t in traces), Fraction(0))
    if not myopic:
        assert expected == planner.decide(initial, horizon).value
    return dict(horizon=horizon, policy='myopic' if myopic else 'planned',
        first_action=planner.decide(initial, 1 if myopic else horizon).action,
        expected_return=str(expected), expected_tests=str(Fraction(sum(len(t['steps']) for t in traces), len(traces))),
        exact_fault_answers=sum(t['physical_fault_unique'] for t in traces),
        observational_class_answers=sum(t['observable_class_identified'] for t in traces), traces=traces)


def minimum_diagnostic_tests(signatures, initial):
    """Independent all-partitions DP: expected tests to identify the I/O class.

    This is a second objective, kept separate from the loss-minus-cost planner.
    No call to Thinker's MDP solver; no reward-based early stop.
    """
    @lru_cache(None)
    def solve(state):
        if len({signatures[f] for f in state}) == 1:
            return Fraction(0)
        costs = []
        for index in range(len(VECTORS)):
            groups = defaultdict(list)
            for fault in state:
                groups[signatures[fault][index]].append(fault)
            if len(groups) > 1:
                costs.append(1 + sum((Fraction(len(g), len(state)) * solve(tuple(g))
                    for g in groups.values()), Fraction(0)))
        assert costs
        return min(costs)
    return solve(initial)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    if args.out.exists():
        raise ValueError('Use a fresh report path')
    bench, signatures, provenance = load()
    model, initial = build_model(signatures)
    classes = defaultdict(list)
    for fault in initial:
        classes[signatures[fault]].append(fault)
    evaluations = [evaluate(model, signatures, initial, horizon, myopic)
                   for horizon in range(1, 5) for myopic in (False, True)]
    for planned, myopic in zip(evaluations[::2], evaluations[1::2]):
        assert Fraction(planned['expected_return']) >= Fraction(myopic['expected_return'])
    source_paths = ['thinker/mdp.py', 'examples/circuit_diagnosis/probe.py']
    report = dict(circuit='ISCAS c17', inputs=list(bench[0]), outputs=list(bench[1]),
        gates=[list(g) for g in bench[2]], input_vectors=32, hypotheses=len(initial),
        fault_model='Healthy or exactly one gate-output net stuck at 0 or 1; no branch/input/timing/noise/multiple faults.',
        prior='Uniform over the 13 physical hypotheses', test_cost=1, loss='number of remaining hypotheses minus one',
        checked_fault_vector_cases=len(initial) * len(VECTORS), observational_classes=list(classes.values()),
        reachable_belief_states=len(model.losses),
        minimum_expected_tests_for_observable_class=str(minimum_diagnostic_tests(signatures, initial)),
        evaluations=evaluations, source_provenance=provenance,
        code_sha256={p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in source_paths},
        scope='Direct reuse of existing generic MDP solver; not yet an Engine/Four Riders journal run. '
              'Three source descriptions agree on every modeled fault/input case; no full Verilog simulator was run.')
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(report, indent=2) + '\n')
    compact = {k: v for k, v in report.items() if k not in ('evaluations', 'source_provenance', 'code_sha256')}
    compact['evaluations'] = [{k: v for k, v in e.items() if k != 'traces'} for e in evaluations]
    print(json.dumps(compact, indent=2))


if __name__ == '__main__':
    main()
