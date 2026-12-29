from __future__ import annotations

from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from typing import Any, Callable, Generic, TypeVar, Union
from .errors_support import E, T, U


class InvariantViolationError(DomainError):
    """Raised when a mathematical or grading invariant is violated."""

    def __init__(self, message: str) -> None:
        super().__init__("INVARIANT_VIOLATION", message)
