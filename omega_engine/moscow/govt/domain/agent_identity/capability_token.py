"""Capability Token Entity for Agent Identity.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.entities.entity import Entity
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp


@dataclass(slots=True, eq=False)
class CapabilityToken(Entity[Identifier]):
    """Entity capturing a bounded capability granted to an agent."""

    capability_name: str = ""
    expires_at: UtcTimestamp | None = None
    authority_effect: str = "None"

    def __init__(self, token_id: str | Identifier, capability_name: str, expires_at: UtcTimestamp, authority_effect: str = "None") -> None:
        if authority_effect != "None":
            raise DomainInvariantError("AUTHORITY_VIOLATION", f"AuthorityEffect must be None, got {authority_effect}")
        self.id = token_id if isinstance(token_id, Identifier) else Identifier(token_id)
        self.capability_name = capability_name
        self.expires_at = expires_at
        self.authority_effect = authority_effect
