from __future__ import annotations
from dataclasses import dataclass, field
from typing import Any, Callable, Generic, List, Optional, Sequence, Tuple, TypeVar

try:
    from .coloured_operad import AntiMorphism, Residual, Witness, EMPTY
except (ImportError, ValueError):
    from coloured_operad import AntiMorphism, Residual, Witness, EMPTY
from .hott_support import T, U, identity_path, refl, transport, transport_along_path


@dataclass(frozen=True)
class HallucinationWitness:
    """Witness that kills a claimed path or implementation equivalence."""

    claimed_source: str
    claimed_target: str
    antibody_name: str
    inner_witness: Witness

    def kills(self, candidate: object) -> bool:
        return True

    def describe(self) -> str:
        return f"Hallucination detected by {self.antibody_name}: claimed Path({self.claimed_source} ≡ {self.claimed_target}) falsified: {self.inner_witness.describe()}"
