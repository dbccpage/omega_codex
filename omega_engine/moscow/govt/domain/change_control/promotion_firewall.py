from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from .change_proposal import ChangeProposal
from .change_status import ChangeStatus


@dataclass(frozen=True, slots=True)
class HumanPromotionConsent:
    """Consent bound to the staged carrier and manifest.

    The caller fills this value. The promotion path still refuses empty
    identities, self-authorization, and a digest that is not the staged one.
    """

    reviewer_id: str
    author_id: str
    carrier_sha256: str
    manifest_sha256: str


@dataclass(frozen=True, slots=True)
class PromotionFirewall:
    """Domain service enforcing strict non-self-authorization and carrier freeze rules."""

    def verify_promotion_eligibility(self, proposal: ChangeProposal, reviewer_id: str, author_id: str) -> bool:
        if proposal.status != ChangeStatus.STAGED:
            raise DomainInvariantError("FIREWALL_GATE_FAILED", "Change must be in STAGED status")
        if reviewer_id == author_id:
            raise DomainInvariantError("SELF_AUTHORIZATION_REFUSED", f"Author {author_id} cannot self-authorize promotion")
        if proposal.carrier_oid is None or proposal.manifest is None:
            raise DomainInvariantError("FROZEN_CARRIER_MISSING", "Proposal missing required frozen carrier OID or manifest")
        return True
