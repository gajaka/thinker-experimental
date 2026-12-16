"""Exact finite planning of persistent capabilities and deterministic readings.

The hypothesis model, priors, costs and catalogue are supplied. This does not
invent hypotheses or estimate scientific interestingness. Installation changes
capability, never belief. All actions share a pathwise monetary budget and each
consumes one horizon step. Stop costs zero and asserts nothing by itself.
"""
from collections import defaultdict
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import json

from .completion_mdp import CompletionDecision
from .observation_design import ObservationProblem, Sensor, validate_problem, design_observations


def exact(value):
    if type(value) not in (int, Fraction):
        raise ValueError('Costs and priors must be exact int/Fraction values')
    return Fraction(value)


@dataclass(frozen=True)
class AcquisitionState:
    candidates: tuple
    installed: tuple
    budget: Fraction


@dataclass(frozen=True)
class AcquisitionAction:
    cost: Fraction
    # probability, successor state, observed label
    outcomes: tuple


class AcquisitionProblem:
    def __init__(self, baseline, sensors, prior, budget, reading_cost=1):
        self.baseline, self.sensors = deepcopy(baseline), deepcopy(tuple(sensors))
        self.prior = {h: exact(p) for h, p in prior.items()}
        self.hypotheses = tuple(sorted(prior))
        self.budget, self.reading_cost = exact(budget), exact(reading_cost)
        self.queries = tuple(sorted(self.baseline))
        if (not self.queries or not self.hypotheses or len(self.hypotheses) > 32
                or len(self.sensors) > 8 or len(self.queries) > 256
                or self.budget < 0 or self.reading_cost <= 0
                or any(p <= 0 for p in self.prior.values()) or sum(self.prior.values()) != 1):
            raise ValueError('Invalid or oversized finite acquisition contract')
        if any(set(row) != set(prior) or any(not isinstance(v, str) or not v for v in row.values())
               for row in self.baseline.values()):
            raise ValueError('Baseline must predict a nonempty label for every hypothesis')
        self.signatures = {h: tuple(self.baseline[q][h] for q in self.queries) for h in self.hypotheses}
        validate_problem(ObservationProblem(self.hypotheses, self.signatures, self.sensors, self.budget))
        for sensor in self.sensors:
            exact(sensor.cost)
            if set(sensor.queries) != set(self.queries):
                raise ValueError('All sensors must share the declared input domain')
            for row in sensor.queries.values():
                for value in row.values():
                    if type(value) not in (int, str):
                        raise ValueError('Sensor outcomes must be integer or text labels')
        self.by_name = {s.name: s for s in self.sensors}
        self.initial = AcquisitionState(self.hypotheses, (), self.budget)
        self.actions = lru_cache(maxsize=4096)(self._actions)

    def validate_state(self, state):
        if (not isinstance(state, AcquisitionState) or not state.candidates
                or state.candidates != tuple(sorted(set(state.candidates)))
                or not set(state.candidates) <= set(self.hypotheses)
                or state.installed != tuple(sorted(set(state.installed)))
                or not set(state.installed) <= set(self.by_name)
                or any(not self.by_name[s].available for s in state.installed)
                or not 0 <= exact(state.budget) <= self.budget):
            raise ValueError('Invalid acquisition state')

    def posterior(self, state):
        mass = sum(self.prior[h] for h in state.candidates)
        return {h: self.prior[h] / mass for h in state.candidates}

    def prediction(self, state, action, hypothesis):
        kind, name = action.split(':', 1)
        if kind == 'install':
            return 'installed'
        if kind == 'test':
            return self.baseline[name][hypothesis]
        if kind == 'probe':
            return json.dumps([self.by_name[s].queries[name][hypothesis] for s in state.installed], separators=(',', ':'))
        raise ValueError('Unknown action kind')

    def _actions(self, state):
        self.validate_state(state)
        choices = {}
        if len(state.candidates) == 1:
            return choices
        for name, sensor in sorted(self.by_name.items()):
            if sensor.available and name not in state.installed and sensor.cost <= state.budget:
                nxt = AcquisitionState(state.candidates, tuple(sorted(state.installed + (name,))), state.budget - sensor.cost)
                choices['install:' + name] = AcquisitionAction(Fraction(sensor.cost), ((Fraction(1), nxt, 'installed'),))
        if self.reading_cost <= state.budget:
            for kind in ('test', 'probe'):
                if kind == 'probe' and not state.installed:
                    continue
                for q in self.queries:
                    name = kind + ':' + q
                    groups = defaultdict(list)
                    for h in state.candidates:
                        groups[self.prediction(state, name, h)].append(h)
                    if len(groups) < 2:
                        continue  # Positive-cost, deterministic non-information is dominated by stop.
                    posterior = self.posterior(state)
                    outcomes = tuple((sum(posterior[h] for h in group),
                                      AcquisitionState(tuple(group), state.installed, state.budget - self.reading_cost), label)
                                     for label, group in sorted(groups.items()))
                    choices[name] = AcquisitionAction(self.reading_cost, outcomes)
        return choices

    def transition(self, state, action, output):
        if action not in self.actions(state):
            raise ValueError('Action is unavailable, unaffordable or uninformative')
        for _, nxt, label in self.actions(state)[action].outcomes:
            if label == output:
                return nxt
        raise ValueError('Observation contradicts every retained hypothesis')


class AcquisitionPlanner:
    """Completion probability first, expected combined cost second, lexical ties."""
    def __init__(self, problem, kinds=('install', 'test', 'probe'), classes=None, max_states=50000):
        self.problem, self.kinds = problem, frozenset(kinds)
        self.classes = dict(classes) if classes is not None else {h: h for h in problem.hypotheses}
        if set(self.classes) != set(problem.hypotheses) or not self.kinds <= {'install', 'test', 'probe'}:
            raise ValueError('Invalid planner objective or action family')
        self.max_states, self.visited = max_states, 0
        self._solve = lru_cache(maxsize=None)(self._compute)

    def decide(self, state, horizon):
        self.problem.validate_state(state)
        if type(horizon) is not int or not 0 <= horizon <= 8:
            raise ValueError('Reference planner horizon must be 0..8')
        return self._solve(state, horizon)

    def _compute(self, state, horizon):
        self.visited += 1
        if self.visited > self.max_states:
            raise ValueError('Exact planning state limit exceeded; no optimality claim')
        done = len({self.classes[h] for h in state.candidates}) == 1
        if done or horizon == 0:
            return CompletionDecision(None, Fraction(int(done)), Fraction(0), ())
        best, selected, scores = (Fraction(0), Fraction(0)), None, []
        for name, action in sorted(self.problem.actions(state).items()):
            if name.split(':', 1)[0] not in self.kinds:
                continue
            successors = [(p, self._solve(nxt, horizon - 1)) for p, nxt, _ in action.outcomes]
            probability = sum((p * d.probability for p, d in successors), Fraction(0))
            cost = action.cost + sum((p * d.cost for p, d in successors), Fraction(0))
            scores.append((name, probability, cost))
            if (probability, -cost) > best:
                best, selected = (probability, -cost), name
        return CompletionDecision(selected, best[0], -best[1], tuple(scores))


class StagedAcquisitionPlanner:
    """Primary class first, minimum sufficient installation next, probes last.

All phases use the same remaining total budget and action horizon as the joint
policy. This is a declared baseline restriction, not a globally optimal policy.
"""
    def __init__(self, problem):
        self.problem = problem
        self.primary = AcquisitionPlanner(problem, ('test',), problem.signatures)
        self.probes = AcquisitionPlanner(problem, ('probe',))
        self._solve = lru_cache(maxsize=None)(self._compute)

    def decide(self, state, horizon):
        self.problem.validate_state(state)
        if type(horizon) is not int or not 0 <= horizon <= 8:
            raise ValueError('Reference planner horizon must be 0..8')
        return self._solve(state, horizon)

    def choose(self, state, horizon):
        p = self.problem
        if horizon == 0 or len(state.candidates) == 1:
            return None
        if len({p.signatures[h] for h in state.candidates}) > 1:
            return self.primary.decide(state, horizon).action
        existing = {h: p.signatures[h] + tuple(p.by_name[s].queries[q][h]
                    for s in state.installed for q in p.queries) for h in state.candidates}
        if len(set(existing.values())) == len(state.candidates):
            return self.probes.decide(state, horizon).action
        sensors = tuple(Sensor(s.name, s.cost, s.available, {q: {h: row[h] for h in state.candidates}
                        for q, row in s.queries.items()}) for s in p.sensors if s.name not in state.installed)
        design = design_observations(ObservationProblem(state.candidates, existing, sensors, state.budget))
        chosen = design['selected']
        if chosen is None or len(chosen['sensors']) >= horizon:
            return None
        future = AcquisitionState(state.candidates, tuple(sorted(state.installed + tuple(chosen['sensors']))),
                                  state.budget - Fraction(chosen['cost']))
        if self.probes.decide(future, horizon - len(chosen['sensors'])).probability == 0:
            return None  # Do not install when no successful reading can follow.
        return 'install:' + chosen['sensors'][0]

    def _compute(self, state, horizon):
        action = self.choose(state, horizon)
        if action is None:
            return CompletionDecision(None, Fraction(int(len(state.candidates) == 1)), Fraction(0), ())
        a = self.problem.actions(state)[action]
        successors = [(p, self._solve(nxt, horizon - 1)) for p, nxt, _ in a.outcomes]
        probability = sum((p * d.probability for p, d in successors), Fraction(0))
        cost = a.cost + sum((p * d.cost for p, d in successors), Fraction(0))
        return CompletionDecision(action, probability, cost, ((action, probability, cost),))
