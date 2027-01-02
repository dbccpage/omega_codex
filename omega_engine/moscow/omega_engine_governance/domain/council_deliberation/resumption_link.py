"""Child-only provenance for resuming an unfinished motion. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_governance.domain.council_deliberation.council_profile import CouncilProfile
from omega_engine_governance.domain.council_deliberation.decision import (
    DecisionContext,
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)


def _require_digest(value: Digest) -> None:
    if type(value) is not Digest or value != Digest.sha256(value):
        raise DomainInvariantError("INVALID_RESUMPTION_LINK")


@dataclass(frozen=True, slots=True)
class ResumptionLink:
    source_session_id: str
    source_context_digest: Digest
    source_receipt_digest: Digest
    profile_id: str
    profile_digest: Digest
    child_context_digest: Digest
    request_id: str
    command_digest: Digest

    def __post_init__(self) -> None:
        for identifier in (self.source_session_id, self.profile_id, self.request_id):
            require_identifier(identifier)
        for digest in (self.source_context_digest, self.source_receipt_digest,
                       self.profile_digest, self.child_context_digest, self.command_digest):
            _require_digest(digest)

    def to_payload(self) -> dict:
        return {
            "source_session_id": self.source_session_id,
            "source_context_digest": self.source_context_digest.value,
            "source_receipt_digest": self.source_receipt_digest.value,
            "profile_id": self.profile_id, "profile_digest": self.profile_digest.value,
            "child_context_digest": self.child_context_digest.value,
            "request_id": self.request_id, "command_digest": self.command_digest.value,
        }

    @classmethod
    def bound_to(
        cls, *, source_session_id: str, child_session_id: str,
        source_context_digest: Digest, source_receipt_digest: Digest,
        profile_id: str, profile_digest: Digest, child_context_digest: Digest, request_id: str,
    ) -> ResumptionLink:
        for identifier in (source_session_id, child_session_id, profile_id, request_id):
            require_identifier(identifier)
        if source_session_id == child_session_id:
            raise DomainInvariantError("RESUMPTION_SELF_REFERENCE")
        for digest in (source_context_digest, source_receipt_digest, profile_digest, child_context_digest):
            _require_digest(digest)
        digest = content_digest(canonical_bytes({
            "schema": "oegov-resumption-command-v1", "kind": "RESUME_NO_QUORUM",
            "source_session_id": source_session_id, "child_session_id": child_session_id,
            "source_context_digest": source_context_digest.value,
            "source_receipt_digest": source_receipt_digest.value,
            "profile_id": profile_id, "profile_digest": profile_digest.value,
            "request_id": request_id, "child_context_digest": child_context_digest.value,
        }))
        return cls(source_session_id, source_context_digest, source_receipt_digest, profile_id,
                   profile_digest, child_context_digest, request_id, digest)

    def validate_for(self, child_session_id: str, context: DecisionContext) -> None:
        """Validate local bindings; source availability and ancestry are not recursively verified."""
        self.__post_init__()
        if type(context) is not DecisionContext or context.motion_revision < 2:
            raise DomainInvariantError("INVALID_RESUMPTION_LINK")
        profile = CouncilProfile(self.profile_id, context.council_id, context.roster_revision,
                                 context.seats, context.contract_digest, context.policy_id, context.jurisdiction)
        if self.child_context_digest != context.digest or self.profile_digest != profile.digest:
            raise DomainInvariantError("INVALID_RESUMPTION_LINK")
        expected = self.bound_to(
            source_session_id=self.source_session_id, child_session_id=child_session_id,
            source_context_digest=self.source_context_digest, source_receipt_digest=self.source_receipt_digest,
            profile_id=self.profile_id, profile_digest=self.profile_digest,
            child_context_digest=self.child_context_digest, request_id=self.request_id,
        )
        if self != expected:
            raise DomainInvariantError("INVALID_RESUMPTION_LINK")
