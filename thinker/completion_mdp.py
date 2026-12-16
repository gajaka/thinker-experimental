"""Exact lexicographic finite-horizon planning: completion, then expected cost."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache


@dataclass(frozen=True)
class CompletionDecision:
    action: object
    probability: Fraction
    cost: Fraction
    scores: tuple


class CompletionPlanner:
    """Maximize goal-reaching probability, then minimize total expected cost.

    Stopping is allowed everywhere; already reaching a goal stops immediately.
    No reward weight is silently substituted for the lexicographic objective.
    """
    def __init__(self, model, goals):
        self.model, self.goals = model, frozenset(goals)
        if not self.goals or not self.goals <= set(model.losses):
            raise ValueError('Completion goals must be a nonempty subset of states')
        self._solve = lru_cache(maxsize=None)(self._compute)

    def decide(self, state, horizon):
        if state not in self.model.losses or type(horizon) is not int or horizon < 0:
            raise ValueError('Unknown state or invalid horizon')
        return self._solve(state, horizon)

    def _compute(self, state, horizon):
        stop = Fraction(int(state in self.goals))
        if horizon == 0 or stop:
            return CompletionDecision(None, stop, Fraction(0), ())
        best, selected, scores = (stop, Fraction(0)), None, []
        for name, action in sorted(self.model.actions[state].items()):
            successors = [(o, self._solve(o.target, horizon - 1)) for o in action.outcomes]
            probability = sum((o.probability * d.probability for o, d in successors), Fraction(0))
            cost = action.cost + sum((o.probability * d.cost for o, d in successors), Fraction(0))
            scores.append((name, probability, cost))
            if (probability, -cost) > best:
                best, selected = (probability, -cost), name
        return CompletionDecision(selected, best[0], -best[1], tuple(scores))
