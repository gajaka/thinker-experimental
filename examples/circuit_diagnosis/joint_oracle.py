"""Independent small-table policy recursion: raw rows and bit masks only.

Does not call AcquisitionProblem.actions/transition or either policy's solver.
This is an executable cross-check of a finite recurrence, not a formal proof.
"""
from fractions import Fraction
from functools import lru_cache


def oracle(problem):
    names = problem.hypotheses
    weights = tuple(problem.prior[h] for h in names)
    baseline = tuple(tuple(problem.baseline[q][h] for h in names) for q in problem.queries)
    sensors = tuple((s.available, Fraction(s.cost), tuple(tuple(s.queries[q][h] for h in names)
                    for q in problem.queries)) for s in problem.sensors)
    reading_cost = problem.reading_cost

    @lru_cache(None)
    def solve(candidates, installed, budget, time):
        indices = [i for i in range(len(names)) if candidates & (1 << i)]
        if len(indices) == 1:
            return Fraction(1), Fraction(0)
        if time == 0:
            return Fraction(0), Fraction(0)
        options = [(Fraction(0), Fraction(0))]
        for j, (available, cost, _) in enumerate(sensors):
            if available and not installed & (1 << j) and cost <= budget:
                pr, tail = solve(candidates, installed | (1 << j), budget - cost, time - 1)
                options.append((pr, cost + tail))
        if reading_cost <= budget:
            rows = list(baseline)
            if installed:
                rows += [tuple(tuple(sensors[j][2][q][i] for j in range(len(sensors)) if installed & (1 << j))
                               for i in range(len(names))) for q in range(len(baseline))]
            for row in rows:
                groups = {}
                for i in indices:
                    groups[row[i]] = groups.get(row[i], 0) | (1 << i)
                if len(groups) == 1:
                    continue
                total = sum(weights[i] for i in indices)
                pr, cost = Fraction(0), reading_cost
                for subset in groups.values():
                    probability = sum(weights[i] for i in indices if subset & (1 << i)) / total
                    p, c = solve(subset, installed, budget - reading_cost, time - 1)
                    pr += probability * p; cost += probability * c
                options.append((pr, cost))
        return max(options, key=lambda pair: (pair[0], -pair[1]))

    def evaluate(state, horizon):
        mask = sum(1 << names.index(h) for h in state.candidates)
        imask = sum(1 << j for j, s in enumerate(problem.sensors) if s.name in state.installed)
        return solve(mask, imask, state.budget, horizon)
    return evaluate
