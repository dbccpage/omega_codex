from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError


class OperadDomainError(DomainError, ValueError):
    """Base exception for operadic domain and invariant failures."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"OPERAD_DOMAIN_ERROR[{code}]: {detail}")
