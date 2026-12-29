from __future__ import annotations

from dataclasses import dataclass
from .colours import ColourSignature
from .errors import OperadAssociativityError
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .operation import OperationSignature
from . import planar
from .planar_support import _left_bracketing, _right_bracketing, compose_colour_signatures


@dataclass(frozen=True)
class TreeCompositionWitness:
    """Record that both bracketings of one sequential insertion were composed.

    Sequential associativity is the statement

        (f o_i g) o_{i + j} h == f o_i (g o_j h)

    for ``0 <= i < arity(f)`` and ``0 <= j < arity(g)``. The witness carries the
    two composite signatures that were actually computed. It certifies this one
    instance at the level of colour signatures; it is not a proof of the axiom
    in general and says nothing about the operations' behaviour.
    """

    left_path: str
    right_path: str
    is_associative: bool
    details: str
    left_composite: ColourSignature | None = None
    right_composite: ColourSignature | None = None

    @classmethod
    def verify_sequential_associativity(
        cls, f: OperationSignature, g: OperationSignature, h: OperationSignature, i: int, j: int
    ) -> Result[TreeCompositionWitness, OperadAssociativityError]:
        left = planar._left_bracketing(f.signature, g.signature, h.signature, i, j)
        if left.is_err:
            return Err(OperadAssociativityError(f"left bracketing refused: {left.error.message}"))
        right = planar._right_bracketing(f.signature, g.signature, h.signature, i, j)
        if right.is_err:
            return Err(OperadAssociativityError(f"right bracketing refused: {right.error.message}"))
        left_sig = left.unwrap()
        right_sig = right.unwrap()
        left_path = f"({f.op_id} o_{i} {g.op_id}) o_{i + j} {h.op_id}"
        right_path = f"{f.op_id} o_{i} ({g.op_id} o_{j} {h.op_id})"
        if left_sig != right_sig:
            return Err(
                OperadAssociativityError(
                    f"bracketings disagree: {left_path} = {left_sig} but {right_path} = {right_sig}"
                )
            )
        return Ok(
            cls(
                left_path=left_path,
                right_path=right_path,
                is_associative=True,
                details=f"both bracketings composed to {left_sig}",
                left_composite=left_sig,
                right_composite=right_sig,
            )
        )
