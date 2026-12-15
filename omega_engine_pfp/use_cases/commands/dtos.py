"""dtos.py — Typed Command DTOs for CQRS Write Boundary.

AuthorityEffect: None.
Immutable Data Transfer Objects for state-modifying operations and domain mutations.
"""

from __future__ import annotations

import datetime
import uuid
from dataclasses import dataclass, field
from typing import Any, Sequence

from omega_engine_operations.domain.rop.result import Refusal
from omega_engine_pfp.domain.bounded_contexts.governance.immune.danger_gate import (
    Signal1AstMatch,
    Signal2DangerState,
)
from omega_engine_pfp.domain.entities.turn_driver_state import (
    DriverMovePacket,
    EngineTurnStateV1,
)


@dataclass(frozen=True, slots=True)
class CommandDTO:
    """Base Command DTO."""

    command_id: str = field(default_factory=lambda: str(uuid.uuid4()))
    created_at: str = field(
        default_factory=lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
    )


# ------------------------------------------------------------------------------
# 1. Drive Turn Command & Result
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class DriveTurnCommand(CommandDTO):
    """Command to execute a turn step against the engine driver."""

    state: EngineTurnStateV1 = field(default=None)  # type: ignore[assignment]
    candidate: DriverMovePacket = field(default=None)  # type: ignore[assignment]
    signal1_matches: Sequence[Signal1AstMatch] = ()
    signal2_danger: Signal2DangerState | None = None
    detector_votes: int = 1


@dataclass(frozen=True, slots=True)
class DriveTurnResult:
    """Outcome of driving a turn step."""

    status: str
    new_state: EngineTurnStateV1 | None = None
    quarantined: bool = False
    receipt_digest: str | None = None
    refusal: Refusal | None = None


# ------------------------------------------------------------------------------
# 2. LLM Turn Creation & Candidate Submission
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class CreateTurnCommand(CommandDTO):
    """Command to initialize a new LLM turn execution run root."""

    task_id: str = ""
    prompt: str = ""
    candidate_budget: int = 4
    operation_budget: int = 16


@dataclass(frozen=True, slots=True)
class CreateTurnResult:
    """Outcome of creating an LLM turn run root."""

    run_root_id: str
    task_id: str
    prompt: str


@dataclass(frozen=True, slots=True)
class SubmitCandidateCommand(CommandDTO):
    """Command to submit a candidate artifact to a run root."""

    run_root_id: str = ""
    candidate_id: str = ""
    content: str = ""
    token_count: int = 0


@dataclass(frozen=True, slots=True)
class SubmitCandidateResult:
    """Outcome of submitting a candidate."""

    success: bool
    candidate_id: str


# ------------------------------------------------------------------------------
# 3. Code Change Lifecycle Commands
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class CreateCodeChangeProposalCommand(CommandDTO):
    """Command to construct a code change proposal."""

    proposal_id: str = ""
    target_file: str = ""
    diff_content: str = ""
    rationale: str = ""


@dataclass(frozen=True, slots=True)
class CreateCodeChangeProposalResult:
    """Outcome of creating a code change proposal."""

    proposal_id: str
    is_valid: bool


@dataclass(frozen=True, slots=True)
class SubmitPatchCandidateCommand(CommandDTO):
    """Command to submit a patch candidate within a code change session."""

    session_id: str = ""
    patch_id: str = ""
    diff_content: str = ""


@dataclass(frozen=True, slots=True)
class SubmitPatchCandidateResult:
    """Outcome of submitting a patch candidate."""

    patch_id: str
    status: str


@dataclass(frozen=True, slots=True)
class FinalizeCodeChangeRunCommand(CommandDTO):
    """Command to finalize and seal a code change session."""

    session_id: str = ""
    commit_message: str = ""


@dataclass(frozen=True, slots=True)
class FinalizeCodeChangeRunResult:
    """Outcome of finalizing a code change session."""

    session_id: str
    receipt_digest: str


# ------------------------------------------------------------------------------
# 4. Obstruction Elimination Command
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class EliminateObstructionCommand(CommandDTO):
    """Command to eliminate an obstruction from a prompt artifact via retraction."""

    artifact_id: str = ""
    obstruction_id: str = ""
    retraction_vector: tuple[int, ...] = ()


@dataclass(frozen=True, slots=True)
class EliminateObstructionResult:
    """Outcome of eliminating an obstruction."""

    eliminated: bool
    obstruction_id: str


# ------------------------------------------------------------------------------
# 5. Corpus Freezing Command
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class FreezeCorpusCommand(CommandDTO):
    """Command to cryptographically seal and freeze a dataset corpus."""

    corpus_id: str = ""
    dataset_paths: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class FreezeCorpusResult:
    """Outcome of freezing a corpus."""

    corpus_id: str
    digest: str


# ------------------------------------------------------------------------------
# 6. Research Intake Command
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class IntakeResearchSourcesCommand(CommandDTO):
    """Command to process research sources into an intake queue."""

    source_queue: tuple[str, ...] = ()
    objective: str = ""


@dataclass(frozen=True, slots=True)
class IntakeResearchSourcesResult:
    """Outcome of research source intake."""

    admitted_count: int
    rejected_count: int


# ------------------------------------------------------------------------------
# 7. Pipeline Execution Command
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ExecuteStagePipelineCommand(CommandDTO):
    """Command to execute a curriculum stage pipeline."""

    pipeline_name: str = ""
    stages: tuple[str, ...] = ()
    parameters: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class ExecuteStagePipelineResult:
    """Outcome of executing a stage pipeline."""

    pipeline_name: str
    completed: bool
    stage_receipts: tuple[dict[str, Any], ...] = ()
