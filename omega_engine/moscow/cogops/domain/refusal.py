"""Closed refusal catalog. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class RefusalCode(str, Enum):
    OUTSIDE_CONTAINMENT = "OUTSIDE_CONTAINMENT"
    UNKNOWN_KIND = "UNKNOWN_KIND"
    SUBJECT_MISSING = "SUBJECT_MISSING"
    DIGEST_MISMATCH = "DIGEST_MISMATCH"
    UNREADABLE_SUBJECT = "UNREADABLE_SUBJECT"
    UNKNOWN_PROBE = "UNKNOWN_PROBE"
    KIND_PROBE_MISMATCH = "KIND_PROBE_MISMATCH"
    NO_APPLICABLE_PROBES = "NO_APPLICABLE_PROBES"
    UNSUPPORTED_SUBJECT = "UNSUPPORTED_SUBJECT"
    LEDGER_CONFLICT = "LEDGER_CONFLICT"
    EXECUTION_UNAVAILABLE = "EXECUTION_UNAVAILABLE"
    PRIME_RULE_ZERO_BREACH = "PRIME_RULE_ZERO_BREACH"
    APPARATUS_TARGET_NOT_FOUND = "APPARATUS_TARGET_NOT_FOUND"


@dataclass(frozen=True, slots=True, eq=True)
class Refusal:
    code: RefusalCode
    detail: str

    def __post_init__(self) -> None:
        if type(self.code) is not RefusalCode:
            raise TypeError("Refusal.code must be RefusalCode")
        if type(self.detail) is not str:
            raise TypeError("Refusal.detail must be str")
