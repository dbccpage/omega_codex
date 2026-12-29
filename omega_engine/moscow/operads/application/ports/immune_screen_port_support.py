from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence

DANGER_SEVERITIES = frozenset({"LOW", "MEDIUM", "HIGH", "CRITICAL"})


def _text(value: object, label: str) -> str:
    if type(value) is not str or not value.strip():
        raise ValueError(f"{label} must be a non-empty str")
    return value


def _count(value: object, label: str) -> int:
    if type(value) is not int or value < 0:
        raise ValueError(f"{label} must be an exact int >= 0")
    return value


_EXPORTS = [
    "DANGER_SEVERITIES",
    "DetectorIdentity",
    "DetectorMatch",
    "HostDangerObservation",
    "ImmuneEvidenceRefusal",
    "ImmuneScreenPort",
    "ImmuneVerdict",
    "SensorReading",
]
