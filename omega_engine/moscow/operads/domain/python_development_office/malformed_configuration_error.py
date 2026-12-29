from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .python_dev_office_domain_error import PythonDevOfficeDomainError


class MalformedConfigurationError(PythonDevOfficeDomainError):
    """Raised when architecture configuration is structurally invalid or contains duplicates."""

    def __init__(self, detail: str) -> None:
        super().__init__("MALFORMED_CONFIG", detail)
