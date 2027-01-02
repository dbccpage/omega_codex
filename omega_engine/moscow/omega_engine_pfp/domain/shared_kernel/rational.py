"""Shared Kernel: Rational Value Object with canonical wire parsing.

Enforces exact rational p/q in lowest terms with strict exact-type equality.
AuthorityEffect: None.
"""

from __future__ import annotations

import math
import re
from dataclasses import dataclass

from .result import Ok, Refusal, Result
from .value_parse import ValueParseCode, ValueParseRefusal


@dataclass(frozen=True)
class Rational:
    """Canonical exact rational p/q in lowest terms (q > 0, gcd(|p|, q) = 1)."""

    numerator: int
    denominator: int

    def __post_init__(self) -> None:
        if not isinstance(self.numerator, int) or isinstance(self.numerator, bool):
            raise TypeError("Numerator must be an integer")
        if not isinstance(self.denominator, int) or isinstance(self.denominator, bool):
            raise TypeError("Denominator must be an integer")
        if self.denominator <= 0:
            raise ValueError(f"Denominator must be strictly positive, got {self.denominator}")
        g = math.gcd(abs(self.numerator), self.denominator)
        if g > 1:
            object.__setattr__(self, "numerator", self.numerator // g)
            object.__setattr__(self, "denominator", self.denominator // g)

    @classmethod
    def parse_wire(cls, raw: object) -> Result[Rational, ValueParseRefusal]:
        """Parse an untrusted rational without throwing across the boundary."""
        if not isinstance(raw, str):
            return Refusal(ValueParseRefusal(ValueParseCode.TYPE, "rational wire value must be a string"))
        if len(raw) > 256:
            return Refusal(ValueParseRefusal(ValueParseCode.TOO_LONG, "rational wire value exceeds 256 characters"))
        match = re.fullmatch(r"(-?[0-9]+)/([1-9][0-9]*)", raw.strip())
        if not match:
            return Refusal(ValueParseRefusal(ValueParseCode.FORMAT, "rational wire value must match p/q with q > 0"))
        num = int(match.group(1))
        den = int(match.group(2))
        return Ok(cls(num, den))

    def to_wire(self) -> str:
        return f"{self.numerator}/{self.denominator}"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        if not isinstance(other, Rational):
            return False
        return self.numerator == other.numerator and self.denominator == other.denominator

    def __hash__(self) -> int:
        return hash((type(self), self.numerator, self.denominator))

    def __repr__(self) -> str:
        return f"Rational({self.numerator}/{self.denominator})"


__all__ = ["Rational"]
