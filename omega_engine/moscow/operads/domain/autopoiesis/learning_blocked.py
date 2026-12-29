from __future__ import annotations
from omega_engine.moscow.operads.domain.domain_error import DomainError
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


class LearningBlocked(DomainError, RuntimeError):
    """A prerequisite or sufficient independent evidence is unavailable."""
