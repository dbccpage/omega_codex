from __future__ import annotations
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Mapping
from .planar_substitution import OperadOperation, SubstitutionError
from .planar_substitution import substitute as _substitute
from .workflow_graph_support import (
    REQUIRED_WORKFLOW_KEYS,
    _pipeline_step,
    _require_keys,
    unknown_operations,
    validate_workflow,
)


@dataclass(frozen=True, slots=True)
class DangerSignalPolicy:
    """Policy for the immune checks on workflow transitions.

    The checks themselves are applied in the application layer
    (`application/immune_guards.py`) through the immune port.
    `allosteric_quorum_threshold` is exact (int or Fraction in (0, 1)).
    """

    enforce_danger_gate: bool = True
    quarantine_on_critical: bool = True
    allosteric_quorum_threshold: Fraction = Fraction(1, 2)

    def __post_init__(self) -> None:
        if type(self.enforce_danger_gate) is not bool:
            raise TypeError("enforce_danger_gate must be boolean")
        if type(self.quarantine_on_critical) is not bool:
            raise TypeError("quarantine_on_critical must be boolean")
        threshold = self.allosteric_quorum_threshold
        if type(threshold) is int:
            threshold = Fraction(threshold)
        if type(threshold) is not Fraction:
            raise TypeError("allosteric_quorum_threshold must be an exact int or Fraction")
        if not 0 < threshold < 1:
            raise ValueError("allosteric_quorum_threshold must be in (0, 1)")
        object.__setattr__(self, "allosteric_quorum_threshold", threshold)
