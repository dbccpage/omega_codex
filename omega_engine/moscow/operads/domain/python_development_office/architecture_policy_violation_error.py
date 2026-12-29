from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .python_dev_office_domain_error import PythonDevOfficeDomainError


class ArchitecturePolicyViolationError(PythonDevOfficeDomainError):
    """Raised when an inward dependency or layer boundary invariant is breached."""

    def __init__(self, consumer: str, provider: str, detail: str) -> None:
        super().__init__(
            "ARCHITECTURE_INVERSION",
            f"module {consumer!r} illegally depends on {provider!r}: {detail}",
        )
