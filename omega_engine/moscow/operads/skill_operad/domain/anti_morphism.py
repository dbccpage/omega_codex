from __future__ import annotations

import ast
from dataclasses import dataclass
from typing import Any, Callable, List, Optional, Tuple
from .evidence import ConcreteWitness, Residual, Witness
from .antibodies_support import (
    make_ast_pattern_antibody,
    pullback_antibody,
    scan_source_for_pitfalls,
)


@dataclass(frozen=True)
class AntiMorphism:
    """An anti-morphism / antibody that attempts to kill or challenge candidate code/states."""

    name: str
    source_colors: Tuple[str, ...]
    killer: Callable[[Any, Any], Optional[Witness]]

    def apply(self, candidate: Any, context: Any = None) -> Tuple[Optional[Witness], Residual]:
        witness = self.killer(candidate, context)
        if witness is not None and getattr(witness, "kills", lambda c: True)(candidate):
            return (witness, Residual(claims=(), unverified=(witness.describe(),), risk_score=1.0))
        return (None, Residual(claims=(f"survived {self.name}",), unverified=(), risk_score=0.1))
