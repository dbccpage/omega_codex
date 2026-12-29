from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .operad_domain_error import OperadDomainError


class Refusal(OperadDomainError):
    """Typed refusal at an execution or parser port boundary."""

    def __init__(self, code: str, message: str, locus: str = "ddc_execution") -> None:
        super().__init__(code, message)
        self.message = message
        self.locus = locus
