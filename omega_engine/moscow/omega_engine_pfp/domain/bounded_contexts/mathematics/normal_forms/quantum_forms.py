"""Meron involutive cancellation normal form (MIC-NF) over exact rationals.

AuthorityEffect: None.

The check runs in the native host action `micnf_verify`
(`omega_solvers::cert_normal_forms::micnf`). A malformed declaration raises
`ValueError` (a missing field `KeyError`) with the retired Python text.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

from ..exact.native import NativeRefusal, invoke

ACTION = "micnf_verify"


@dataclass(frozen=True)
class MicnfResult:
    """Verification result for Meron Involutive Cancellation Normal Form."""

    terminal: str
    pairs: tuple[tuple[str, str], ...]
    survivors: tuple[str, ...]
    signed_sum: Fraction
    survivor_sum: Fraction


def _weight(value: Any) -> Any:
    if isinstance(value, (float, complex)):
        return {"float": repr(value)}
    if isinstance(value, bool):
        return int(value)
    if isinstance(value, (int, str)):
        return value
    if isinstance(value, Fraction):
        return str(value)
    return str(value)


def _sign(value: Any) -> Any:
    return value if isinstance(value, str) else int(value)


def _sector(sector: Mapping[str, Any]) -> dict[str, Any]:
    wire: dict[str, Any] = {}
    if "path_id" in sector:
        wire["path_id"] = str(sector["path_id"])
    if "weight" in sector:
        wire["weight"] = _weight(sector["weight"])
    if "sign" in sector and "path_id" in sector and "weight" in sector:
        wire["sign"] = _sign(sector["sign"])
    return wire


def verify_micnf(
    sectors: Sequence[Mapping[str, Any]],
    cancellation_ids: Sequence[str],
    involution_map: Mapping[str, str],
) -> MicnfResult:
    """Check involution, fixed-point freedom, sign reversal, weight preservation
    and non-negative survivors."""
    payload = {
        "sectors": [_sector(sector) for sector in sectors],
        "cancellation_ids": [str(x) for x in cancellation_ids],
        "involution_map": {
            str(k): str(v) for k, v in involution_map.items() if v is not None
        },
    }
    try:
        wire = invoke(ACTION, payload)
    except NativeRefusal as refusal:
        if refusal.code == "MICNF_MISSING_FIELD":
            raise KeyError(refusal.message.strip("'")) from refusal
        raise ValueError(refusal.message) from refusal
    return MicnfResult(
        terminal=wire["terminal"],
        pairs=tuple((a, b) for a, b in wire["pairs"]),
        survivors=tuple(wire["survivors"]),
        signed_sum=Fraction(wire["signed_sum"]),
        survivor_sum=Fraction(wire["survivor_sum"]),
    )
