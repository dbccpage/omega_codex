from __future__ import annotations

import hashlib
import json
from contextlib import AbstractContextManager
from dataclasses import asdict, dataclass
from typing import Iterable, Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from .autopoiesis_error import AutopoiesisError
from .ports import ArtifactLocation, HarvestVaultPort
from .learning_support import (
    KINDS,
    LEARNER_VERSION,
    OUTCOMES,
    artifact_text_digest,
    canonical,
    digest,
)
from .evaluation_case import EvaluationCase


class EvaluationPort(Protocol):
    """Trusted evaluator, supplied independently of the candidate's edits."""

    evaluation_id: str
    model_dependent: bool
    cases: tuple[EvaluationCase, ...]
    allowed_paths: Sequence[str]

    def run(
        self,
        root: str,
        candidate: LearningCandidate,
        case: EvaluationCase,
        context: CallerContext,
        trial: int,
    ) -> Result[EvaluationObservation, AutopoiesisError]: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .caller_context import CallerContext
    from .evaluation_observation import EvaluationObservation
    from .learning_candidate import LearningCandidate
