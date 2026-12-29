from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


@dataclass(frozen=True)
class QualityThresholds:
    """Mechanical limits imposed by the versioned policy."""

    physical_loc: int
    cyclomatic_complexity: int
    nesting_depth: int
    function_span: int
    arguments: int

    def __post_init__(self) -> None:
        values = (
            self.physical_loc,
            self.cyclomatic_complexity,
            self.nesting_depth,
            self.function_span,
            self.arguments,
        )
        if any((value < 1 for value in values)):
            raise ValueError("quality thresholds must be positive integers")
