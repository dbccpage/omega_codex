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
from .colour import Colour


@dataclass
class Operation:
    """
    Multi-ary morphism K : (T1, ..., Tn) -> Tout in the symbolic registry.
    Corresponds to one registered skill.
    """

    id: str
    name: str
    source: List[Colour]
    target: Colour
    equivariant: bool = False
    residual_effect: str = "unknown"
    impl: Optional[Callable[..., Any]] = None

    @property
    def arity(self) -> int:
        return len(self.source)
