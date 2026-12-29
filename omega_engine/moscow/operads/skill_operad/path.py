from __future__ import annotations
from dataclasses import dataclass, field
from typing import Any, Callable, Generic, List, Optional, Sequence, Tuple, TypeVar

try:
    from .coloured_operad import AntiMorphism, Residual, Witness, EMPTY
except (ImportError, ValueError):
    from coloured_operad import AntiMorphism, Residual, Witness, EMPTY
from .hott_support import T, U, identity_path, refl, transport, transport_along_path


@dataclass(frozen=True)
class Path(Generic[T]):
    """
    A 1-cell / Path p : source = target in the space of code states or signatures.
    Satisfies 1-groupoid operations: refl, inv, concat.
    """

    source: T
    target: T
    steps: Tuple[str, ...] = ()
    antibodies_passed: Tuple[str, ...] = ()
    witness: Optional[Witness] = None
    residual: Residual = field(default_factory=lambda: EMPTY)

    @property
    def is_valid(self) -> bool:
        return self.witness is None

    def inv(self) -> Path[T]:
        """Invert the path: inv(p) : target = source."""
        inv_steps = tuple((f"inv({s})" for s in reversed(self.steps)))
        return Path(
            source=self.target,
            target=self.source,
            steps=inv_steps,
            antibodies_passed=self.antibodies_passed,
            witness=self.witness,
            residual=self.residual,
        )

    def concat(self, other: Path[T]) -> Path[T]:
        """
        Transitive composition of paths (path concatenation):
        If self : x = y and other : y = z, then self.concat(other) : x = z.
        """
        from .path_obstruction_witness import PathObstructionWitness

        if self.target != other.source and str(self.target) != str(other.source):
            return Path(
                source=self.source,
                target=other.target,
                steps=self.steps + ("MISMATCH_BOUNDARY",) + other.steps,
                antibodies_passed=(),
                witness=PathObstructionWitness(
                    path_source=str(self.source),
                    path_target=str(other.target),
                    fibration_name="EndpointMatching",
                    detail=f"Target endpoint {self.target!r} does not match source endpoint {other.source!r}",
                ),
                residual=self.residual.absorb(other.residual).absorb(
                    Residual(obligations=("path_endpoint_mismatch",), risk=1.0)
                ),
            )
        failing_witness = self.witness or other.witness
        return Path(
            source=self.source,
            target=other.target,
            steps=self.steps + other.steps,
            antibodies_passed=self.antibodies_passed + other.antibodies_passed,
            witness=failing_witness,
            residual=self.residual.absorb(other.residual),
        )

    def __matmul__(self, other: Path[T]) -> Path[T]:
        """Infix operator for path concatenation: p @ q."""
        return self.concat(other)
