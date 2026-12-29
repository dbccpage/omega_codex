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


class ColorMismatch(OperadError, TypeError):
    def __init__(self, slot: int, expected: str, got: str, outer: str, inner: str):
        super().__init__(
            f"Color mismatch at slot {slot} of {outer!r}: expected {expected!r}, got {got!r} from {inner!r}"
        )
        self.slot = slot
        self.expected = expected
        self.got = got
