"""Host-owned council configuration for public meeting creation. AuthorityEffect: None."""

from dataclasses import dataclass

from omega_engine_governance.domain.council_deliberation.council_jurisdiction import (
    CouncilJurisdiction,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    STANDARD_POLICY,
    CouncilSeat,
    DecisionContext,
    canonical_bytes,
    configured_seats,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


def motion_digest(text: str) -> Digest:
    if type(text) is not str or not text.strip() or len(text) > 65536:
        raise DomainInvariantError("INVALID_MOTION_TEXT")
    try:
        return content_digest(text.encode("utf-8"))
    except UnicodeError as exc:
        raise DomainInvariantError("INVALID_MOTION_TEXT") from exc


@dataclass(frozen=True, slots=True)
class CouncilProfile:
    profile_id: str
    council_id: str
    roster_revision: str
    seats: tuple[CouncilSeat, ...]
    contract_digest: Digest
    policy_id: str = STANDARD_POLICY
    jurisdiction: CouncilJurisdiction | None = None

    def __post_init__(self) -> None:
        require_identifier(self.profile_id)
        object.__setattr__(self, "seats", configured_seats(
            self.council_id, self.roster_revision, self.seats, self.contract_digest, self.policy_id,
        ))
        if self.jurisdiction is not None:
            if type(self.jurisdiction) is not CouncilJurisdiction:
                raise DomainInvariantError("INVALID_COUNCIL_JURISDICTION")
            self.jurisdiction.__post_init__()
            self.jurisdiction.validate_council(self.council_id)

    def to_payload(self) -> dict:
        return {
            "profile_id": self.profile_id, "council_id": self.council_id,
            "roster_revision": self.roster_revision,
            "seats": [seat.to_payload() for seat in self.seats],
            "contract_digest": self.contract_digest.value, "policy_id": self.policy_id,
            **({"jurisdiction": self.jurisdiction.to_payload()} if self.jurisdiction is not None else {}),
        }

    @property
    def digest(self) -> Digest:
        return content_digest(canonical_bytes({
            "schema": "oegov-council-profile-v2" if self.jurisdiction is not None else "oegov-council-profile-v1",
            **self.to_payload(),
        }))

    def context_for(
        self, motion_id: str, motion_revision: int, motion_text: str, evidence_digest: Digest,
        *, appeal_binding: Digest | None = None,
    ) -> DecisionContext:
        return DecisionContext(
            self.council_id, self.roster_revision, self.seats, motion_id, motion_revision,
            motion_digest(motion_text), evidence_digest, self.contract_digest, self.policy_id, self.jurisdiction, appeal_binding,
        )
