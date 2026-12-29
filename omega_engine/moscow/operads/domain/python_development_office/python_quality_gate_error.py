from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError


class PythonQualityGateError(DomainError):
    """Base fail-closed error for the quality gate."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")
