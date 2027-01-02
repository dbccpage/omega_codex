"""Change Proposal Aggregate Root.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.shared_kernel.entities.aggregate_root import AggregateRoot
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp
from .change_proposal_promoted import ChangeProposalPromoted
from .change_proposal_staged import ChangeProposalStaged
from .change_status import ChangeStatus
from .mutation_manifest_v1 import MutationManifestV1


@dataclass(slots=True, eq=False)
class ChangeProposal(AggregateRoot[Identifier]):
    """Aggregate root managing change proposal lifecycle, event emission, and promotion gates."""

    title: str = ""
    target_ref: str = "main"
    carrier_oid: Digest | None = None
    manifest: MutationManifestV1 | None = None
    status: ChangeStatus = ChangeStatus.PROPOSED

    def stage(self, carrier_oid: Digest, manifest: MutationManifestV1) -> None:
        if self.status not in (ChangeStatus.PROPOSED, ChangeStatus.REVIEWED):
            raise DomainInvariantError("INVALID_CHANGE_STATE", f"Cannot stage change in {self.status.value} state")
        self.carrier_oid = carrier_oid
        self.manifest = manifest
        self.status = ChangeStatus.STAGED

        event = ChangeProposalStaged(
            event_id=Identifier(f"evt-stage-{self.id.value}", Identifier.event("0"*64).kind),
            aggregate_id=self.id,
            event_type="CHANGE_PROPOSAL_STAGED",
            occurred_at=UtcTimestamp.now(),
            version=self.version.next(),
            payload_digest=carrier_oid,
        )
        self.record_event(event)

    def promote(self, consent: object) -> None:
        from .promotion_firewall import HumanPromotionConsent, PromotionFirewall

        if self.status != ChangeStatus.STAGED:
            raise DomainInvariantError("UNSTAGED_PROMOTION_REFUSED", "Cannot promote a change proposal that is not staged")
        if type(consent) is not HumanPromotionConsent:
            raise DomainInvariantError(
                "PROMOTION_CONSENT_MISSING",
                "Promotion requires human consent bound to the staged carrier",
            )
        reviewer_id = consent.reviewer_id.strip()
        author_id = consent.author_id.strip()
        if not reviewer_id or not author_id:
            raise DomainInvariantError(
                "PROMOTION_CONSENT_MISSING",
                "Promotion requires a reviewer and an author",
            )
        PromotionFirewall().verify_promotion_eligibility(self, reviewer_id, author_id)
        if self.carrier_oid is None or self.manifest is None:
            raise DomainInvariantError(
                "FROZEN_CARRIER_MISSING",
                "Proposal missing required frozen carrier OID or manifest",
            )
        if self.carrier_oid.value != consent.carrier_sha256.strip().lower():
            raise DomainInvariantError(
                "PROMOTION_CARRIER_MISMATCH",
                "Consent is not bound to the staged carrier",
            )
        if self.manifest.manifest_sha256 != consent.manifest_sha256.strip().lower():
            raise DomainInvariantError(
                "PROMOTION_MANIFEST_MISMATCH",
                "Consent is not bound to the staged manifest",
            )
        self.status = ChangeStatus.PROMOTED

        event = ChangeProposalPromoted(
            event_id=Identifier(f"evt-prom-{self.id.value}", Identifier.event("0"*64).kind),
            aggregate_id=self.id,
            event_type="CHANGE_PROPOSAL_PROMOTED",
            occurred_at=UtcTimestamp.now(),
            version=self.version.next(),
            payload_digest=self.carrier_oid or Digest("0"*64),
        )
        self.record_event(event)
