"""Associativity finding value object."""

from __future__ import annotations

from dataclasses import dataclass

from .law_outcome import LawOutcome


@dataclass(frozen=True, slots=True)
class AssociativityFinding:
    """One declared law, evaluated against the composition table."""

    left_composite: str
    right_composite: str
    declared_equal_id: str
    outcome: LawOutcome
    computed_left: str | None
    computed_right: str | None
    detail: str

    def render(self) -> str:
        return f"{self.outcome.value:13s} {self.declared_equal_id}  {self.detail}"
