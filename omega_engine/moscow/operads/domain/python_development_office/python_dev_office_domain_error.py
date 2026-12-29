from __future__ import annotations
from omega_engine.moscow.operads.domain.domain_error import DomainError
from omega_engine.moscow.operads.domain.operad.errors import DomainError


class PythonDevOfficeDomainError(DomainError, ValueError):
    """Base exception for python development office domain invariant violations."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"PYTHON_DEV_OFFICE_DOMAIN_ERROR[{code}]: {detail}")
