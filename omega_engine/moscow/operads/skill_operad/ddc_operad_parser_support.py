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
DDC_CANONICAL_LETTERS = ("E", "R", "C", "I", "Λ", "D", "M", "T")
LETTER_SYNONYMS = {"L": "Λ", "Lambda": "Λ", "\\Lambda": "Λ", "Meta": "Λ"}
SORT_STATE = "State"
SORT_PROOF = "Proof"
SORT_RECEIPT = "Receipt"
SORT_AUDIT = "Audit"
SORT_CONTRACT = "Contract"
SORT_LEDGER = "Ledger"
SORT_CODE = "Code"
SORT_PAPER = "Paper"
OPERAD_MAPPING_DEFAULTS: dict[str, tuple[tuple[str, ...], str, str]] = {
    "C": ((SORT_STATE,), SORT_STATE, "context_exposure"),
    "R": ((SORT_STATE,), SORT_RECEIPT, "residual_projection"),
    "E": ((SORT_RECEIPT, SORT_PROOF), SORT_RECEIPT, "exact_repair"),
    "M": ((SORT_RECEIPT,), SORT_AUDIT, "typed_refusal"),
    "Λ": ((SORT_RECEIPT, SORT_CONTRACT), SORT_STATE, "structural_lift"),
    "D": ((SORT_STATE,), SORT_STATE, "scale_descent"),
    "I": ((SORT_RECEIPT, SORT_LEDGER), SORT_LEDGER, "merkle_integration"),
    "T": ((SORT_LEDGER,), SORT_RECEIPT, "terminalization"),
}


def _canonical_fraction(val: Any) -> Fraction | None:
    if val is None:
        return None
    if isinstance(val, Fraction):
        return val
    if isinstance(val, (int, float)):
        return Fraction(val).limit_denominator(1000000)
    if isinstance(val, str):
        val = val.strip()
        if not val or val == "None":
            return None
        if "/" in val:
            parts = val.split("/")
            if len(parts) == 2:
                try:
                    return Fraction(int(parts[0]), int(parts[1]))
                except ValueError:
                    return None
        try:
            return Fraction(val)
        except ValueError:
            return None
    return None


def _format_fraction(val: Fraction | None) -> str | None:
    if val is None:
        return None
    if val.denominator == 1:
        return str(val.numerator)
    return f"{val.numerator}/{val.denominator}"


def _normalize_letter(letter: str) -> str:
    cleaned = letter.strip()
    return LETTER_SYNONYMS.get(cleaned, cleaned)


_EXPORTS = [
    "DDC_CANONICAL_LETTERS",
    "DdcMorphismMapping",
    "DdcOperadParser",
    "DdcParsedStep",
    "OperadCompositionReceipt",
]
