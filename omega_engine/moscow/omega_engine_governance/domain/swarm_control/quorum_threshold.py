"""Quorum Threshold Value Object.

AuthorityEffect: None.

The approval share is an exact ``Fraction``. A float is refused with
``InexactThresholdError``: the decimal ``0.66`` is not the rational 33/50, and an
equality at the threshold must be decided, not rounded. The default is ``Fraction(33, 50)``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction


class InexactThresholdError(ValueError):
    """The approval share was not an exact ``Fraction``; ``code`` is the typed refusal."""

    code = "EXACT_THRESHOLD_REQUIRED"

    def __init__(self, value: object) -> None:
        super().__init__(
            f"{self.code}: required_aye_fraction must be a Fraction, got {type(value).__name__}"
        )


def require_exact_aye_fraction(value: object) -> Fraction:
    """Return ``value`` if it is a ``Fraction`` in (1/2, 1]; refuse anything else."""
    if type(value) is not Fraction:
        raise InexactThresholdError(value)
    if value <= Fraction(1, 2) or value > 1:
        raise ValueError("required_aye_fraction must be strictly greater than 1/2 and <= 1")
    return value


@dataclass(frozen=True, slots=True)
class QuorumThreshold:
    """Rigorous mathematical threshold specification for council deliberation voting."""

    total_eligible_members: int = 3
    min_participating_members: int = 2
    required_aye_fraction: Fraction = Fraction(33, 50)

    def __post_init__(self) -> None:
        if self.total_eligible_members <= 0:
            raise ValueError("total_eligible_members must be > 0")
        if self.min_participating_members <= 0 or self.min_participating_members > self.total_eligible_members:
            raise ValueError("min_participating_members must be between 1 and total_eligible_members")
        require_exact_aye_fraction(self.required_aye_fraction)
