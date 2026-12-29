from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Generic, List, Optional, Sequence, Tuple, TypeVar
from .antibodies import AntiMorphism
from .evidence import HallucinationWitness, PathObstructionWitness, Residual, Witness, EMPTY
from .hott_support import T, identity_path, refl, transport, transport_along_path
from .path import Path


@dataclass(frozen=True)
class Homotopy2Cell(Generic[T]):
    name: str
    source_path: Path[T]
    target_path: Path[T]
    residual: Residual = field(default_factory=lambda: EMPTY)

    def __post_init__(self) -> None:
        if (
            self.source_path.source != self.target_path.source
            or self.source_path.target != self.target_path.target
        ):
            raise ValueError(
                f"Boundary mismatch for 2-cell {self.name!r}: p: {self.source_path.source} -> {self.source_path.target} vs q: {self.target_path.source} -> {self.target_path.target}"
            )

    @property
    def is_valid(self) -> bool:
        return self.source_path.is_valid and self.target_path.is_valid

    def compose_vertical(self, other: Homotopy2Cell[T]) -> Homotopy2Cell[T]:
        if self.target_path != other.source_path:
            raise ValueError("Vertical composition target-source path mismatch")
        return Homotopy2Cell(
            name=f"({other.name} ∘_v {self.name})",
            source_path=self.source_path,
            target_path=other.target_path,
            residual=self.residual.absorb(other.residual),
        )

    def compose_horizontal(self, other: Homotopy2Cell[T]) -> Homotopy2Cell[T]:
        p_comp = self.source_path.concat(other.source_path)
        q_comp = self.target_path.concat(other.target_path)
        return Homotopy2Cell(
            name=f"({self.name} ∘_h {other.name})",
            source_path=p_comp,
            target_path=q_comp,
            residual=self.residual.absorb(other.residual),
        )
