from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Generic, List, Optional, Sequence, Tuple, TypeVar
from .antibodies import AntiMorphism
from .evidence import HallucinationWitness, PathObstructionWitness, Residual, Witness, EMPTY

T = TypeVar("T")


def refl(x: T) -> Path[T]:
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
    return refl(candidate)


def transport_along_path(
    path: Path[T],
    predicate_fibration: Callable[[T], Tuple[bool, Optional[Witness]]],
    fibration_name: str = "InvariantFibration",
) -> Tuple[bool, Optional[Witness], Residual]:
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
