"""Use an acquisition policy inside the existing research/skill/review loop."""
from .contracts import Plan, Stop
from .research import ResearchPlanner, require


def state_record(state):
    return dict(candidates=list(state.candidates), installed=list(state.installed), budget=str(state.budget))


class AcquisitionResearchPlanner(ResearchPlanner):
    def decision(self, view):
        problem, solver, state, remaining = self.adapter.acquisition_context(view.graph)
        limit = view.resources.get('limits', {}).get('max_attempts')
        horizon = remaining if limit is None else min(remaining, max(0, limit - view.attempts - 1))
        d = solver.decide(state, horizon)
        cause = ('unique' if len(state.candidates) == 1 else
                 'horizon_limit' if horizon == 0 and remaining == 0 else
                 'control_budget' if horizon == 0 else
                 'no_affordable_informative_actions' if not problem.actions(state) else 'policy_stop')
        return dict(policy=self.adapter.config['policy'], state=state_record(state), remaining_actions=remaining,
                    horizon=horizon, action=d.action, cause='selected' if d.action else cause,
                    completion_probability=str(d.probability), expected_combined_cost=str(d.cost),
                    scores={a: dict(completion_probability=str(pr), expected_combined_cost=str(c)) for a, pr, c in d.scores},
                    objective='Physical singleton probability first, expected installation plus reading cost second.')

    def decide(self, view):
        prior = super().decide(view)
        if isinstance(prior, Stop):
            return prior
        problem, _, state, _ = self.adapter.acquisition_context(view.graph)
        available = {c['id'] for c in prior.candidates if c['eligible']}
        require(available == set(problem.actions(state)) | {'report'}, 'Acquisition model and operation catalogue disagree')
        decision = self.decision(view)
        selected = decision['action'] or 'report'
        for c in prior.candidates:
            c['planning'] = decision if c['id'] == selected else dict(
                role='report' if c['id'] == 'report' else c['id'].split(':', 1)[0],
                score=decision['scores'].get(c['id']),
                considered_by_policy=c['id'] in decision['scores'])
        return Plan(prior.candidates, selected,
                    'Use the declared %s acquisition policy under the shared path budget and action horizon; '
                    'installation is not an observation. %s.' % (decision['policy'], decision['cause']))
