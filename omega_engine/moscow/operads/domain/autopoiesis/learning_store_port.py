from __future__ import annotations

import hashlib
import json
from contextlib import AbstractContextManager
from dataclasses import asdict, dataclass
from typing import Iterable, Protocol, Sequence
from typing import Callable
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


class LearningStorePort(Protocol):
    vault: HarvestVaultPort

    def enqueue(self, episode: LearningEpisodeV1) -> Result[str, AutopoiesisError]: ...

    def run_serial(
        self,
        job_id: str,
        action: Callable[[LearningSessionPort, dict | None], Result[dict, AutopoiesisError]],
        *,
        retry: bool = False,
    ) -> Result[dict, AutopoiesisError]: ...

    def finish_receipt(self, job_id: str, receipt: dict) -> Result[dict, AutopoiesisError]: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .learning_episode_v1 import LearningEpisodeV1
    from .learning_session_port import LearningSessionPort
