from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Generic, List, Optional, Sequence, Tuple, TypeVar

try:
    from .coloured_operad import AntiMorphism, Residual, Witness, EMPTY
except (ImportError, ValueError):
    from coloured_operad import AntiMorphism, Residual, Witness, EMPTY
T = TypeVar("T")
U = TypeVar("U")
_EXPORTS = [
    "HallucinationWitness",
    "Homotopy2Cell",
    "Path",
    "PathObstructionWitness",
    "identity_path",
    "refl",
    "transport",
    "transport_along_path",
]


def refl(x: T) -> Path[T]:
    """Identity path (Reflexivity): refl(x) : x = x."""
    from .path import Path

    return Path(
        source=x,
        target=x,
        steps=(f"refl({x})",),
        antibodies_passed=(),
        witness=None,
        residual=EMPTY,
    )


def identity_path(candidate: T) -> Path[T]:
    """Alias for refl(candidate)."""
    return refl(candidate)


def transport_along_path(
    path: Path[T],
    predicate_fibration: Callable[[T], Tuple[bool, Optional[Witness]]],
    fibration_name: str = "InvariantFibration",
) -> Tuple[bool, Optional[Witness], Residual]:
    """
    Transports an invariant property across path p : source = target.
    Verifies that the target satisfies the invariant predicate.
    """
    from .path_obstruction_witness import PathObstructionWitness

    if not path.is_valid:
        return (False, path.witness, path.residual)
    ok, witness = predicate_fibration(path.target)
    if not ok:
        obstr = PathObstructionWitness(
            path_source=str(path.source),
            path_target=str(path.target),
            fibration_name=fibration_name,
            detail=witness.describe() if witness else "Invariant failed at target",
        )
        return (
            False,
            obstr,
            path.residual.absorb(Residual(obligations=(obstr.describe(),), risk=1.0)),
        )
    return (True, None, path.residual)


def transport(
    candidate: T,
    battery: Sequence[AntiMorphism],
    source_reference: Optional[T] = None,
    context: object = None,
) -> Path[T]:
    """
    Transports candidate along the antibody battery.
    If any antibody kills the candidate, produces a Path with a distinguishing HallucinationWitness.
    Otherwise produces a valid Path with accumulated survival residual.
    """
    from .hallucination_witness import HallucinationWitness
    from .path import Path

    passed: List[str] = []
    current_residual = EMPTY
    for antibody in battery:
        witness, r = antibody.apply(candidate, context)
        current_residual = current_residual.absorb(r)
        if witness is not None:
            hw = HallucinationWitness(
                claimed_source=str(source_reference)
                if source_reference is not None
                else "contract",
                claimed_target=str(candidate),
                antibody_name=antibody.name,
                inner_witness=witness,
            )
            return Path(
                source=source_reference if source_reference is not None else candidate,
                target=candidate,
                steps=("transport", f"killed_by_{antibody.name}"),
                antibodies_passed=tuple(passed),
                witness=hw,
                residual=current_residual,
            )
        passed.append(antibody.name)
    return Path(
        source=source_reference if source_reference is not None else candidate,
        target=candidate,
        steps=("transport", "all_antibodies_passed"),
        antibodies_passed=tuple(passed),
        witness=None,
        residual=current_residual,
    )


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .path import Path
