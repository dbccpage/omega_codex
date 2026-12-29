from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .operad_domain_error import OperadDomainError


class ColourMismatchError(OperadDomainError):
    """Raised when an input artifact colour violates the declared source colour."""

    def __init__(self, slot: int, expected: str, actual: str) -> None:
        super().__init__(
            "COLOUR_MISMATCH", f"Input at slot {slot} has colour {actual!r}, expected {expected!r}"
        )
