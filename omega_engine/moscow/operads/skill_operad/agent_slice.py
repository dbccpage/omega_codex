from __future__ import annotations
import json
from dataclasses import dataclass
from itertools import permutations
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

try:
    from .domain.errors import DomainError
    from omega_engine_operations.domain.rop.result import Err, Ok, Result
except (ImportError, ValueError):
    from omega_engine.moscow.operads.skill_operad.domain.errors import DomainError
    from omega_engine_operations.domain.rop.result import Err, Ok, Result
try:
    from .domain.planar import (
        ArgumentCountError,
        ArityMismatch,
        ColorMismatch,
        ColoredOp,
        OperadError,
        _is_pure_identity,
        formal_compose,
        identity,
        nullary,
        receipt_to_residual,
        Term,
    )
    from .domain.evidence import EMPTY, Residual, Witness
    from .domain.antibodies import AntiMorphism
except (ImportError, ValueError):
    from omega_engine.moscow.operads.skill_operad.domain.planar import (
        ArgumentCountError,
        ArityMismatch,
        ColorMismatch,
        ColoredOp,
        OperadError,
        _is_pure_identity,
        formal_compose,
        identity,
        nullary,
        receipt_to_residual,
        Term,
    )
    from omega_engine.moscow.operads.skill_operad.domain.evidence import EMPTY, Residual, Witness
    from omega_engine.moscow.operads.skill_operad.domain.antibodies import AntiMorphism
from .coloured_operad_support import (
    Color,
    _assert_raises,
    _run_tests,
    make_apply_contract,
    make_binary_merge,
    make_principal_developer,
    make_tester,
    make_type_strengthen,
)


class AgentSlice:
    """Sub-operad: an agent may invoke only its licensed operations using ROP Result returns."""

    def __init__(self, name: str, operad: ColouredOperad, allowed: Set[str]) -> None:
        self.name = name
        self.operad = operad
        self.allowed = allowed

    def can_invoke(self, op_id: str) -> bool:
        return op_id in self.allowed

    def invoke(self, op_id: str, *args: Any) -> Result[Any, DomainError]:
        """Invokes licensed operation returning Success(value) or Failure(DomainError)."""
        if not self.can_invoke(op_id):
            return Err(
                DomainError(
                    "PERMISSION_DENIED", f"Agent '{self.name}' not licensed for skill '{op_id}'"
                )
            )
        if op_id not in self.operad.operations:
            return Err(DomainError("UNKNOWN_OPERATION", f"Operation '{op_id}' not found in operad"))
        op = self.operad.operations[op_id]
        if len(args) != op.arity:
            return Err(
                DomainError(
                    "ARITY_MISMATCH",
                    f"Operation '{op_id}' requires {op.arity} inputs, got {len(args)}",
                )
            )
        if op.impl is None:
            return Err(
                DomainError("NOT_IMPLEMENTED", f"No implementation attached for skill '{op_id}'")
            )
        try:
            res = op.impl(*args)
            return Ok(res)
        except Exception as exc:
            return Err(DomainError("EXECUTION_FAILED", f"Skill '{op_id}' execution failed: {exc}"))

    def to_dict(self) -> dict:
        return {
            "agent": self.name,
            "licensed_skills": sorted(self.allowed),
            "colours": sorted(
                {
                    c.name
                    for op_id in self.allowed
                    for c in self.operad.operations[op_id].source
                    + [self.operad.operations[op_id].target]
                }
            ),
        }


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .coloured_operad_coloured_operad import ColouredOperad
