"""AST cochain value objects. Weights and values are exact Fractions.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Optional


@dataclass(frozen=True)
class ASTDefect:
    """Discrete defect detected while projecting Python source into a dependency complex."""

    defect_type: str
    source_module: str
    target_module: Optional[str]
    description: str
    weight: Fraction = Fraction(1)


@dataclass
class ASTEvaluationReport:
    """Numerical obstruction report emitted by the configured functional kernel."""

    phi_1: Fraction
    gamma_2: Fraction
    active_obstruction_count: int
    active_obstructions: List[str]
    is_exact: bool
    is_closed: bool
    chain_condition_holds: bool
    complex_stats: Dict[str, int]
    evidence_sha256: str
    authority_effect: str = "None"

    def to_dict(self) -> Dict[str, Any]:
        return {
            "phi_1": str(self.phi_1),
            "gamma_2": str(self.gamma_2),
            "active_obstruction_count": self.active_obstruction_count,
            "active_obstructions": self.active_obstructions,
            "is_exact": self.is_exact,
            "is_closed": self.is_closed,
            "chain_condition_holds": self.chain_condition_holds,
            "complex_stats": self.complex_stats,
            "evidence_sha256": self.evidence_sha256,
            "authority_effect": self.authority_effect,
        }
