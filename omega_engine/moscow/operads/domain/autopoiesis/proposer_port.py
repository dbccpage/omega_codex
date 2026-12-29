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


class ProposerPort(Protocol):
    def propose(
        self,
        episode: LearningEpisodeV1,
        sources: dict[str, str],
        catalog: dict[str, str],
        context: CallerContext,
    ) -> Result[LearningCandidate | None, AutopoiesisError]: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .caller_context import CallerContext
    from .learning_candidate import LearningCandidate
    from .learning_episode_v1 import LearningEpisodeV1
