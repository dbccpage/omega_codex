from __future__ import annotations

import hashlib
import json
from contextlib import AbstractContextManager
from dataclasses import asdict, dataclass
from typing import Iterable, Protocol, Sequence
from .ports import ArtifactLocation, HarvestVaultPort
from .learning_support import (
    KINDS,
    LEARNER_VERSION,
    OUTCOMES,
    artifact_text_digest,
    canonical,
    digest,
)


from .learning_common import validate_candidate_path


@dataclass(frozen=True)
class FileChange:
    path: str
    content: str

    def __post_init__(self) -> None:
        if type(self.path) is not str or type(self.content) is not str:
            raise TypeError("FileChange path and content must be strings")
        validate_candidate_path(self.path)

