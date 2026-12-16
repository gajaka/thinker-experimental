"""An optional model-based selector inside the existing shared research loop."""
from .contracts import Plan, Stop
from .mdp import FiniteHorizonPlanner
from .research import ResearchPlanner, require


class MDPResearchPlanner(ResearchPlanner):
    """Adapter supplies planning_model(graph) -> (FiniteMDP, state, steps_left).

    All scientific admission, prerequisites, completion and execution remain in
    the shared kernel. The supplied model must describe future admissibility as
    well as outcomes; the kernel checks its current actions against live facts.
    """
    def __init__(self, adapter, registry, *, myopic=False):
        super().__init__(adapter, registry)
        self.myopic = myopic

    def decide(self, view):
        prior = super().decide(view)
        if isinstance(prior, Stop):
            return prior
        model, state, remaining = self.adapter.planning_model(view.graph)
        require(type(remaining) is int and remaining >= 0, 'Invalid decision budget')
        available = {c['id'] for c in prior.candidates if c['eligible']}
        require(available == set(model.actions[state]), 'MDP actions disagree with admitted research operations')
        if remaining == 0:
            return Stop('partial', 'Decision horizon exhausted; the original answer contract remains unmet.')
        # Reserve a control cycle for a final completion/partial report. Wall
        # clock interruption remains an external limit, not a predicted cost.
        limit = view.resources.get('limits', {}).get('max_attempts')
        if limit is not None:
            remaining = min(remaining, max(0, limit - view.attempts))
        horizon = min(1, remaining) if self.myopic else remaining
        choice = FiniteHorizonPlanner(model).decide(state, horizon)
        if choice.action is None:
            return Stop('partial', 'Stopping maximizes the declared remaining reward; this does not establish an answer.')
        scores = dict(choice.scores)
        for candidate in prior.candidates:
            if candidate['eligible']:
                candidate['planning'] = dict(horizon=horizon, expected_return=str(scores[candidate['id']]),
                    policy='myopic' if self.myopic else 'finite-horizon', stop_return='0',
                    criterion='Expected decrease of declared loss minus declared cost; gamma=1')
        return Plan(prior.candidates, choice.action,
            'Compare exact expected returns over %d step(s); selected return %s. '
            'Outcomes and loss are supplied assumptions, not learned scientific value.' % (horizon, choice.value))
