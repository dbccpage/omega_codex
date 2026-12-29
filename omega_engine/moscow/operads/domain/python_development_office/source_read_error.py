from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError


class SourceReadError(DomainError):
    """A source file could not be read as UTF-8."""

    code = "SOURCE_READ_ERROR"

    def __init__(self, path: str, detail: str) -> None:
        self.path = path
        self.detail = detail
        super().__init__(detail)
