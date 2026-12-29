from __future__ import annotations

from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from typing import Callable, Generic, TypeVar, Union
from .errors_support import E, SKILL_SIGNATURE_REFUSAL_CODES, T, U
from .operad_domain_error import OperadDomainError


class ArityMismatchError(OperadDomainError):
    """Raised when operation inputs do not match declared arity."""

    code = "ARITY_MISMATCH"
