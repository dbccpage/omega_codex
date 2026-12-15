"""HarvestSnapshot domain model.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Sequence

from .harvest_record import (
    HarvestRecord,
    compute_merkle_root_v1,
    compute_merkle_root_v2,
)


@dataclass(frozen=True, slots=True)
class HarvestSnapshot:
    """A sealed, immutable snapshot of an ingested directory."""

    snapshot_id: str
    source_name: str
    created_at: str
    records: Sequence[HarvestRecord]
    merkle_root: str
    merkle_profile: str = "v2"

    @classmethod
    def create(
        cls,
        snapshot_id: str,
        source_name: str,
        records: Sequence[HarvestRecord],
        created_at: str | None = None,
        merkle_profile: str = "v2",
    ) -> HarvestSnapshot:
        ts = created_at or datetime.now(timezone.utc).isoformat()
        sorted_records = sorted(records, key=lambda r: r.relative_path)
        if merkle_profile == "v1":
            merkle = compute_merkle_root_v1(sorted_records)
        elif merkle_profile == "v2":
            merkle = compute_merkle_root_v2(sorted_records)
        else:
            raise ValueError(f"Unknown merkle_profile: {merkle_profile!r}")
        return cls(
            snapshot_id=snapshot_id,
            source_name=source_name,
            created_at=ts,
            records=tuple(sorted_records),
            merkle_root=merkle,
            merkle_profile=merkle_profile,
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "snapshot_id": self.snapshot_id,
            "source_name": self.source_name,
            "created_at": self.created_at,
            "record_count": len(self.records),
            "merkle_root": self.merkle_root,
            "merkle_profile": self.merkle_profile,
            "records": [r.to_dict() for r in self.records],
        }


__all__ = ["HarvestSnapshot"]
