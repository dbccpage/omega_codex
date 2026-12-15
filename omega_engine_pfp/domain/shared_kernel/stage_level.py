"""Shared Kernel: StageLevel Value Object.

Enforces exact-type equality rejecting cross-class comparison and type confusion.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class StageLevel:
    """Discrete stratum level in the MSS-N tower (0 to 21+)."""

    level: int

    def __post_init__(self) -> None:
        if not isinstance(self.level, int) or isinstance(self.level, bool):
            raise TypeError("StageLevel must be an integer")
        if self.level < 0:
            raise ValueError(f"StageLevel cannot be negative, got {self.level}")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        if not isinstance(other, StageLevel):
            return False
        return self.level == other.level

    def __hash__(self) -> int:
        return hash((type(self), self.level))

    def __lt__(self, other: object) -> bool:
        if type(self) is not type(other):
            return NotImplemented
        if not isinstance(other, StageLevel):
            return NotImplemented
        return self.level < other.level

    def __le__(self, other: object) -> bool:
        if type(self) is not type(other):
            return NotImplemented
        if not isinstance(other, StageLevel):
            return NotImplemented
        return self.level <= other.level

    def __repr__(self) -> str:
        return f"StageLevel({self.level})"


__all__ = ["StageLevel"]
