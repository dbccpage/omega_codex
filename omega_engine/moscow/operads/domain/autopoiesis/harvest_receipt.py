from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Mapping, Sequence
from .harvest_record import freeze_metadata, unfreeze_metadata


@dataclass(frozen=True, slots=True)
class HarvestReceipt:
    """Verified evidence receipt certifying an autopoietic harvest run."""

    receipt_id: str
    timestamp: str
    teamwork_files_preserved: int
    antibodies_cataloged: int
    skills_mined: int
    antibodies_mined: int
    cas_objects_written: int
    merkle_roots: Mapping[str, str]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "merkle_roots",
            freeze_metadata(self.merkle_roots),
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "receipt_id": self.receipt_id,
            "timestamp": self.timestamp,
            "teamwork_files_preserved": self.teamwork_files_preserved,
            "antibodies_cataloged": self.antibodies_cataloged,
            "skills_mined": self.skills_mined,
            "antibodies_mined": self.antibodies_mined,
            "cas_objects_written": self.cas_objects_written,
            "merkle_roots": dict(unfreeze_metadata(self.merkle_roots)),
            "authority_effect": self.authority_effect,
        }

