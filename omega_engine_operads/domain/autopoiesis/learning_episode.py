"""LearningEpisodeV1 domain model.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass

from .learning_common import EvidenceSource, digest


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

    def __post_init__(self) -> None:
        object.__setattr__(self, "sources", tuple(self.sources))
        object.__setattr__(self, "corrections", tuple(self.corrections))
        object.__setattr__(self, "successes", tuple(self.successes))
        object.__setattr__(self, "errors", tuple(self.errors))

    @property
    def source_bundle_id(self) -> str:
        """Deterministic identity of the source bytes regardless of revision/origin."""
        return digest({"sources": sorted(s.sha256 for s in self.sources)})

    @property
    def ingestion_key(self) -> str:
        """Identity of the ingestion job for deduplicating identical source imports."""
        return digest(
            {
                "sources": sorted(s.sha256 for s in self.sources),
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
                "revision": self.repository_revision,
                "origin": self.origin,
                "terminal_outcome": self.terminal_outcome,
                "sources": sorted((s.reference, s.sha256) for s in self.sources),
                "corrections": self.corrections,
                "successes": self.successes,
                "errors": self.errors,
                "schema": self.schema,
            }
        )

    @property
    def episode_id(self) -> str:
        """Ingestion deduplication key (alias for ingestion_key).

        For outcome-bound evidence identity, use episode_digest.
        """
        return self.ingestion_key

    def to_dict(self) -> dict:
        return asdict(self)


__all__ = ["LearningEpisodeV1"]
