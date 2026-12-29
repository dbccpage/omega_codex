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


class LearningWorkspacePort(Protocol):
    def catalog(
        self, episode: LearningEpisodeV1, *, allowed_paths: Iterable[str] = ()
    ) -> Result[dict[str, str], AutopoiesisError]: ...

    def prepare(
        self, job_id: str, candidate: LearningCandidate, suite: EvaluationPort
    ) -> Result[ArtifactLocation, AutopoiesisError]: ...

    def apply(
        self, path: ArtifactLocation, candidate: LearningCandidate, suite: EvaluationPort
    ) -> Result[str, AutopoiesisError]: ...

    def verify(self, path: ArtifactLocation, revision: str) -> Result[None, AutopoiesisError]: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .evaluation_port import EvaluationPort
    from .learning_candidate import LearningCandidate
    from .learning_episode_v1 import LearningEpisodeV1
