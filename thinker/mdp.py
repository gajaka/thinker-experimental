"""Exact finite-horizon planning for an explicitly supplied finite MDP.

This module optimizes a declared loss/cost model. It does not learn that model,
generate actions, or establish that the loss measures research interestingness.
"""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from types import MappingProxyType


def exact(value):
    if type(value) not in (int, Fraction):
        raise ValueError('Use integers or exact Fractions, not floats or booleans')
    return Fraction(value)


@dataclass(frozen=True)
class Outcome:
    probability: Fraction
    target: object
    label: str


@dataclass(frozen=True)
class Action:
    cost: Fraction
    outcomes: tuple


class FiniteMDP:
    """Nonnegative state losses/costs, exact kernels, optional stopping everywhere.

    A state must include everything relevant to the supplied transition model.
    Remaining horizon is an additional DP state component. A stop has zero
    incremental reward and never, by itself, certifies goal completion.
    """
    def __init__(self, losses, actions):
        if not losses or set(actions) != set(losses):
            raise ValueError('Every state needs a loss and an action table')
        loss_copy = {s: exact(v) for s, v in losses.items()}
        if any(v < 0 for v in loss_copy.values()):
            raise ValueError('Negative loss')
        tables = {}
        for s, choices in actions.items():
            table = {}
            for name, action in choices.items():
                if not isinstance(name, str) or not name or not isinstance(action, Action):
                    raise ValueError('Invalid named action')
                cost = exact(action.cost)
                if cost < 0 or not action.outcomes:
                    raise ValueError('Negative cost or empty outcome kernel')
                outcomes, labels = [], set()
                for o in action.outcomes:
                    p = exact(o.probability)
                    if p <= 0 or o.target not in loss_copy or not o.label or o.label in labels:
                        raise ValueError('Invalid probability, target, or outcome label')
                    labels.add(o.label)
                    outcomes.append(Outcome(p, o.target, o.label))
                if sum(o.probability for o in outcomes) != 1:
                    raise ValueError('Outcome probabilities must sum exactly to one')
                table[name] = Action(cost, tuple(outcomes))
            tables[s] = MappingProxyType(table)
        self.losses = MappingProxyType(loss_copy)
        self.actions = MappingProxyType(tables)

    def reward(self, state, action, target):
        return self.losses[state] - self.losses[target] - self.actions[state][action].cost


@dataclass(frozen=True)
class Decision:
    action: object                 # None means stop, not "the question is answered"
    value: Fraction
    scores: tuple                  # (action id, expected cumulative reward)


class FiniteHorizonPlanner:
    """Bellman recursion, gamma=1; stop wins zero ties, action IDs break others."""
    def __init__(self, model):
        self.model = model
        self._solve = lru_cache(maxsize=None)(self._compute)

    def decide(self, state, horizon):
        if state not in self.model.losses or type(horizon) is not int or horizon < 0:
            raise ValueError('Unknown state or invalid remaining horizon')
        return self._solve(state, horizon)

    def _compute(self, state, horizon):
        if horizon == 0:
            return Decision(None, Fraction(0), ())
        scores = []
        for name, action in sorted(self.model.actions[state].items()):
            value = sum((o.probability * (self.model.reward(state, name, o.target)
                + self._solve(o.target, horizon - 1).value) for o in action.outcomes), Fraction(0))
            scores.append((name, value))
        best = max((v for _, v in scores), default=Fraction(0))
        if best <= 0:
            return Decision(None, Fraction(0), tuple(scores))
        return Decision(next(a for a, v in scores if v == best), best, tuple(scores))
