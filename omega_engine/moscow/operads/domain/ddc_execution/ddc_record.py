from __future__ import annotations

import hashlib
import json
import warnings
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction
from typing import Any, Sequence
from .errors import Refusal
from .ddc_step_support import (
    CANONICAL_RUNES,
    DDC_SHIM_DEPRECATED_REFUSAL,
    RUNE_SYNONYMS,
    emit_ddc_shim_deprecation_warning,
    normalize_rune,
    verify_ddc_candidate_laws,
    verify_merkle_chain,
)


@dataclass(frozen=True)
class DdcRecord:
    """Immutable value object representing one verified transition on a DDC tape."""

    sequence: int
    letter: str
    parent_sha256: str | None
    record_sha256: str
    carrier_hash: str
    phi_1: Fraction | None
    gamma_2: Fraction | None
    payload: dict[str, Any]

    def __post_init__(self) -> None:
        emit_ddc_shim_deprecation_warning("DdcRecord")
        norm_letter = normalize_rune(self.letter)
        if norm_letter not in CANONICAL_RUNES:
            raise ValueError(f"Unknown DDC rune: {self.letter!r}")
        object.__setattr__(self, "letter", norm_letter)

    @property
    def total_residual(self) -> Fraction | None:
        if self.phi_1 is None and self.gamma_2 is None:
            return None
        return (self.phi_1 or Fraction(0)) + (self.gamma_2 or Fraction(0))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, DdcRecord)
        return (
            self.sequence == other.sequence
            and self.letter == other.letter
            and (self.parent_sha256 == other.parent_sha256)
            and (self.record_sha256 == other.record_sha256)
            and (self.carrier_hash == other.carrier_hash)
            and (self.phi_1 == other.phi_1)
            and (self.gamma_2 == other.gamma_2)
            and (self.payload == other.payload)
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.sequence,
                self.letter,
                self.parent_sha256,
                self.record_sha256,
                self.carrier_hash,
                self.phi_1,
                self.gamma_2,
            )
        )
