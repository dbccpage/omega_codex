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
from .evidence_source import EvidenceSource


@dataclass(frozen=True)
class LearningEpisodeV1:
    host: str
    repository_revision: str
    terminal_outcome: str
    sources: tuple[EvidenceSource, ...]
    corrections: tuple[str, ...] = ()
    successes: tuple[str, ...] = ()
    errors: tuple[str, ...] = ()
    origin: str = "session"
    schema: str = "omega.autopoiesis.learning-episode.v1"
    caller_configuration_reference: str | None = None
    caller_budget_reference: str | None = None

    @property
    def ingestion_key(self) -> str:
        """Identity of the ingestion job for deduplicating identical source imports."""
        return digest(
            {
                "sources": sorted((s.sha256 for s in self.sources)),
                "revision": self.repository_revision,
                "origin": self.origin,
            }
        )

    @property
    def episode_digest(self) -> str:
        """Full outcome-bound evidence digest of this evaluated learning episode."""
        return digest(
            {
                "host": self.host,
                "repository_revision": self.repository_revision,
                "terminal_outcome": self.terminal_outcome,
                "sources": sorted((s.sha256 for s in self.sources)),
                "corrections": list(self.corrections),
                "successes": list(self.successes),
                "errors": list(self.errors),
                "origin": self.origin,
                "schema": self.schema,
                "caller_configuration_reference": self.caller_configuration_reference,
                "caller_budget_reference": self.caller_budget_reference,
            }
        )

    @property
    def source_bundle_id(self) -> str:
        return self.ingestion_key

    @property
    def episode_id(self) -> str:
        return self.ingestion_key

    def to_dict(self) -> dict:
        return asdict(self)
