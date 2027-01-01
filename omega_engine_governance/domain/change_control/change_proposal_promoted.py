"""Domain Event for Promoted Change Proposal.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.events.domain_event import DomainEvent


@dataclass(frozen=True, slots=True)
class ChangeProposalPromoted(DomainEvent):
    """Emitted when a change proposal passes promotion firewall and is promoted."""
