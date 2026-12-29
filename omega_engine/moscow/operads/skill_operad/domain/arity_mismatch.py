from __future__ import annotations

from dataclasses import dataclass, field
from typing import Callable, List, Optional, Tuple
from .errors import DomainError
from .evidence import EMPTY, Residual
from .planar_support import (
    Color,
    _is_pure_identity,
    formal_compose,
    identity,
    nullary,
    receipt_to_residual,
)
from .operad_error import OperadError


class ArityMismatch(OperadError, ValueError):
    def __init__(self, expected: int, got: int, context: str):
        super().__init__(f"Arity mismatch in {context}: expected {expected}, got {got}")
        self.expected = expected
        self.got = got
