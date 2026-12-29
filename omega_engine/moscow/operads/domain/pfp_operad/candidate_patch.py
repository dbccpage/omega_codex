from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True)
class CandidatePatch:
    """A candidate code or state repair patch emitted by O_repair."""

    patch_id: str
    target: str
    diff: str
    rationale: str = ""

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.patch_id == other.patch_id
            and self.target == other.target
            and self.diff == other.diff
            and self.rationale == other.rationale
        )

