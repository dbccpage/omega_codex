from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import re


@dataclass(frozen=True, slots=True)
class CheckedFalsePositive:
    """Trusted host witness; construct only after executing an independent check.

    This internal value is not an LLM payload admission boundary. The OEEIS
    RegulatedGuardState adapter executes the checker before constructing it.
    """

    target_operation: str
    subject_sha256: str
    checker_id: str
    evidence_sha256: str

    def __post_init__(self):
        if (
            not self.target_operation
            or not self.checker_id
            or self.checker_id == self.target_operation
        ):
            raise ValueError("INDEPENDENT_CHECKER_REQUIRED")
        if any(
            (
                re.fullmatch("[0-9a-f]{64}", value) is None
                for value in (self.subject_sha256, self.evidence_sha256)
            )
        ):
            raise ValueError("CHECKED_EVIDENCE_REQUIRED")
