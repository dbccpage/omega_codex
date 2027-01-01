from __future__ import annotations

from enum import Enum


class EvidenceStatus(str, Enum):
    """Integrity and verification status of an evidence binding."""

    RECORDED = "RECORDED"
    VERIFIED = "VERIFIED"
    EXPIRED = "EXPIRED"
    TAMPERED = "TAMPERED"
