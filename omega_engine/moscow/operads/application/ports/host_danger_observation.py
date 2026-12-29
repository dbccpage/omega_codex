from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence
from .immune_screen_port_support import DANGER_SEVERITIES, _count, _text


@dataclass(frozen=True, slots=True)
class HostDangerObservation:
    """One Signal 2 observation made by a named host check."""

    kind: str
    severity: str
    defect_count: int
    evidence_digest: str
    observer_id: str
    evidence_spans: tuple[tuple[int, int], ...] = ()

    def __post_init__(self) -> None:
        _text(self.kind, "kind")
        if self.severity not in DANGER_SEVERITIES:
            raise ValueError(f"severity must be one of {sorted(DANGER_SEVERITIES)}")
        _count(self.defect_count, "defect_count")
        _text(self.evidence_digest, "evidence_digest")
        _text(self.observer_id, "observer_id")
        if type(self.evidence_spans) is not tuple:
            raise ValueError("evidence_spans must be a tuple")
