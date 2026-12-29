from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .operad_domain_error import OperadDomainError


class UnknownMorphismError(OperadDomainError):
    """Raised when an operation or metaskill identifier is not registered."""

    def __init__(self, skill_id: str) -> None:
        super().__init__(
            "UNKNOWN_MORPHISM",
            f"Operation or metaskill {skill_id!r} is not registered in operad signature",
        )
