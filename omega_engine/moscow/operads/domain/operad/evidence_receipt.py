from __future__ import annotations

import enum
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, Sequence
from .evidence_observation import EvidenceObservation
from .evidence_type import EvidenceType


@dataclass(frozen=True)
class EvidenceReceipt:
    """Immutable evidence receipt emitted by the operad compiler and runners."""

    receipt_id: str
    evidence_type: EvidenceType
    passed: bool
    observations: tuple[EvidenceObservation, ...] = ()
    metadata: Dict[str, Any] = field(default_factory=dict)
    emitted_at: str = field(default_factory=lambda: datetime.now(timezone.utc).isoformat())

    def to_dict(self) -> Dict[str, Any]:
        return {
            "receipt_id": self.receipt_id,
            "evidence_type": self.evidence_type.value,
            "passed": self.passed,
            "observations": [
                {"key": o.key, "value": o.value, "timestamp": o.timestamp}
                for o in self.observations
            ],
            "metadata": dict(self.metadata),
            "emitted_at": self.emitted_at,
        }
