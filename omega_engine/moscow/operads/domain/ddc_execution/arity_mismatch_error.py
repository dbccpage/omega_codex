from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .operad_domain_error import OperadDomainError


class ArityMismatchError(OperadDomainError):
    """Raised when supplied inputs do not match declared operation arity."""

    def __init__(self, skill_id: str, declared_arity: int, actual_arity: int) -> None:
        super().__init__(
            "ARITY_MISMATCH",
            f"Morphism {skill_id!r} expects arity {declared_arity}, got {actual_arity}",
        )
