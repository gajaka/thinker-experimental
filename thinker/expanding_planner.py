"""Use shared research expansion between explicitly supplied planning phases."""
from .planned_reporting import ReportingResearchPlanner
from .research import ResearchPlanner


class ExpandingResearchPlanner(ReportingResearchPlanner):
    def decide(self, view):
        # No domain identifier or successful candidate appears in this policy.
        # A None problem admits the shared deduction/expansion/check policy.
        if self.adapter.planning_problem(view.graph) is None:
            return ResearchPlanner.decide(self, view)
        return super().decide(view)
