from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .operad_domain_error import OperadDomainError


class PermissionDeniedError(OperadDomainError):
    """Raised when an agent lacks authorization for a morphism or colour escape occurs."""

    def __init__(self, agent_id: str, detail: str) -> None:
        super().__init__("PERMISSION_DENIED", f"Agent {agent_id!r}: {detail}")
