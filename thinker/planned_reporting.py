"""Research planning with an explicit checked reporting action before stopping."""
from dataclasses import dataclass

from .completion_mdp import CompletionPlanner
from .contracts import Plan, Stop
from .mdp import FiniteHorizonPlanner
from .research import ResearchPlanner, require


@dataclass(frozen=True)
class PlanningProblem:
    model: object
    state: object
    remaining: int
    report_action: str
    objective: str = 'loss-cost'
    myopic: bool = False
    goals: tuple = ()


def planning_decision(problem, view):
    """Pure explanation shared by selection and reporting-evidence validation."""
    p = problem
    require(type(p.remaining) is int and p.remaining >= 0, 'Invalid measurement budget')
    require(p.objective in {'loss-cost', 'completion-first'}, 'Unknown objective')
    require(not (p.myopic and p.objective != 'loss-cost'), 'Myopic baseline applies to loss-cost only')
    require(p.state in p.model.losses, 'Unknown planning state')
    remaining = p.remaining
    limit = view.resources.get('limits', {}).get('max_attempts')
    if limit is not None:
        # Current cycle may execute a measurement; retain two later cycles for
        # a report operation and the engine's final completion/partial check.
        remaining = min(remaining, max(0, limit - view.attempts - 1))
    horizon = min(remaining, 1) if p.myopic else remaining
    decision = dict(objective=p.objective, policy='myopic' if p.myopic else 'planned',
                    horizon=horizon, remaining_measurements=p.remaining)
    if not p.model.actions[p.state]:
        return dict(decision, action=None, cause='no_informative_actions', scores={})
    if horizon == 0:
        return dict(decision, action=None, cause='horizon_limit' if p.remaining == 0 else 'control_budget', scores={})
    if p.objective == 'loss-cost':
        d = FiniteHorizonPlanner(p.model).decide(p.state, horizon)
        scores = {a: dict(expected_return=str(v)) for a, v in d.scores}
        return dict(decision, action=d.action, cause='value_stop' if d.action is None else 'selected',
                    expected_return=str(d.value), scores=scores)
    d = CompletionPlanner(p.model, p.goals).decide(p.state, horizon)
    scores = {a: dict(completion_probability=str(pr), expected_cost=str(cost)) for a, pr, cost in d.scores}
    return dict(decision, action=d.action, cause='completion_stop' if d.action is None else 'selected',
                completion_probability=str(d.probability), expected_cost=str(d.cost), scores=scores)


class ReportingResearchPlanner(ResearchPlanner):
    """Adapter supplies planning_problem(graph); actual report is a checked skill.

    The reporting operation records why work ended. Its existence cannot satisfy
    the scientific goal; completion still uses the shared kernel's fact support.
    """
    def decide(self, view):
        prior = super().decide(view)
        if isinstance(prior, Stop):
            return prior
        problem = self.adapter.planning_problem(view.graph)
        available = {c['id'] for c in prior.candidates if c['eligible']}
        require(problem.report_action not in problem.model.actions[problem.state], 'Report is not a measurement')
        require(available == set(problem.model.actions[problem.state]) | {problem.report_action},
                'Planning model disagrees with admitted measurement/report operations')
        decision = planning_decision(problem, view)
        selected = decision['action'] or problem.report_action
        for candidate in prior.candidates:
            candidate['planning'] = decision if candidate['id'] == selected else dict(
                objective=problem.objective, horizon=decision['horizon'],
                score=decision['scores'].get(candidate['id']), role='report' if candidate['id'] == problem.report_action else 'measurement')
        return Plan(prior.candidates, selected,
            'Use the declared %s objective. Decision: %s. Report stopping through a checked graph operation.' %
            (problem.objective, decision['cause']))
