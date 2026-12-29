from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class ArtifactOutput:
    """Immutable reference to an emitted artifact with path and content hash."""

    path: str
    sha256: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, ArtifactOutput)
        return self.path == other.path and self.sha256 == other.sha256

    def __hash__(self) -> int:
        return hash((type(self), self.path, self.sha256))
