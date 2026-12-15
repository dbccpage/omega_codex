from __future__ import annotations
from dataclasses import dataclass, field
from typing import Any, Callable, Generic, List, Optional, Sequence, Tuple, TypeVar

try:
    from .coloured_operad import AntiMorphism, Residual, Witness, EMPTY
except (ImportError, ValueError):
    from coloured_operad import AntiMorphism, Residual, Witness, EMPTY
from .hott_support import T, U, identity_path, refl, transport, transport_along_path


@dataclass(frozen=True)
class PathObstructionWitness:
    """Witness produced when transport across a path fails to preserve a fibration invariant."""

    path_source: str
    path_target: str
    fibration_name: str
    detail: str

    def kills(self, candidate: object) -> bool:
        return True

    def describe(self) -> str:
        return f"Path obstruction in fibration '{self.fibration_name}' along Path({self.path_source} -> {self.path_target}): {self.detail}"
