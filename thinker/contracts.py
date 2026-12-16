"""Values exchanged by the core's reasoning and execution components.

These are internal contracts, not an API/client implementation. The core owns
call order, admission and persistence; a future model adapter can implement
the three component protocols without owning the research loop.
"""
from dataclasses import dataclass, field
from pathlib import Path
from typing import Protocol, Optional


@dataclass(frozen=True)
class Limits:
    max_attempts: int = 12
    max_result_revisions: int = 2
    max_unproductive_attempts: int = 3
    max_seconds: float = 300.0


@dataclass(frozen=True)
class Plan:
    candidates: list
    selected: str
    reason: str


@dataclass(frozen=True)
class Stop:
    status: str  # partial, blocked, complete
    reason: str
    support_ids: list = field(default_factory=list)


@dataclass(frozen=True)
class Result:
    outcome: str
    summary: str
    delta: dict = field(default_factory=dict)
    evidence_ids: list = field(default_factory=list)


@dataclass(frozen=True)
class Review:
    decision: str  # admit, revise
    note: str


@dataclass(frozen=True)
class View:
    graph: dict
    attempts: int
    resources: dict
    history: list
    feedback: list
    completion_criteria: Optional[str]


@dataclass(frozen=True)
class Skill:
    name: str
    operation: str
    instructions: str
    contract: dict
    receipt: dict
    reference_base: str


@dataclass(frozen=True)
class ReviewContext:
    stage: str  # before, after, completion
    view: View
    proposal: dict
    skill: Optional[Skill] = None
    result: Optional[Result] = None


class Planner(Protocol):
    def decide(self, view: View):
        """Return a Plan or Stop after inspecting the current graph and feedback."""


class Executor(Protocol):
    def execute(self, view: View, action: dict, skill: Skill, workspace: Path) -> Result:
        """Perform the chosen procedure; write new evidence in workspace."""

    def revise(self, view: View, action: dict, skill: Skill, result: Result,
               feedback: list, workspace: Path) -> Result:
        """Revise interpretation/delta. Do not repeat external execution here."""


class Reviewer(Protocol):
    def assess(self, rider: str, instructions: str, context: ReviewContext) -> Review:
        """Return a scoped assessment, without modifying the research journal."""
