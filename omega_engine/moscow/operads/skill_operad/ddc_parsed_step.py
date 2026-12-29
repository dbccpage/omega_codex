from __future__ import annotations
from datetime import datetime, timezone
import hashlib
import json
import sys
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

try:
    from .coloured_operad import Colour, ColouredOperad, Operation
    from .coloured_operad import EMPTY, ColoredOp, Residual
except (ImportError, ValueError):
    from coloured_operad import Colour, ColouredOperad, Operation
    from coloured_operad import EMPTY, ColoredOp, Residual
from .ddc_operad_parser_support import (
    DDC_CANONICAL_LETTERS,
    LETTER_SYNONYMS,
    OPERAD_MAPPING_DEFAULTS,
    SORT_AUDIT,
    SORT_CODE,
    SORT_CONTRACT,
    SORT_LEDGER,
    SORT_PAPER,
    SORT_PROOF,
    SORT_RECEIPT,
    SORT_STATE,
    _canonical_fraction,
    _format_fraction,
    _normalize_letter,
)


@dataclass(frozen=True)
class DdcParsedStep:
    """One verified step extracted from a DDC tape record."""

    sequence: int
    letter: str
    parent_sha256: str | None
    record_sha256: str
    before_class: str
    after_class: str
    carrier_hash: str
    witness_hash: str | None
    receipt_sha256: str | None
    phi_1: Fraction | None
    gamma_2: Fraction | None
    payload: dict[str, Any]

    @property
    def total_residual(self) -> Fraction | None:
        if self.phi_1 is None and self.gamma_2 is None:
            return None
        p = self.phi_1 or Fraction(0)
        g = self.gamma_2 or Fraction(0)
        return p + g
