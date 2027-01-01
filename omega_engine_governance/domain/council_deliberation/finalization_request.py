"""Identity of a terminal finalization command. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass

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


@dataclass(frozen=True, slots=True)
class FinalizationRequest:
    request_id: str
    command_digest: Digest

    def __post_init__(self) -> None:
        require_identifier(self.request_id)
        if type(self.command_digest) is not Digest or self.command_digest != Digest.sha256(self.command_digest):
            raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")

    @classmethod
    def bound_to(cls, request_id: str, session_id: str, context: DecisionContext,
                 motion_digest: Digest) -> FinalizationRequest:
        return cls(request_id, content_digest(canonical_bytes({
            "schema": "oegov-finalization-command-v1", "request_id": request_id,
            "session_id": session_id, "context_digest": context.digest.value,
            "motion_digest": motion_digest.value,
        })))

    @classmethod
    def for_command(cls, request_id: str, session_id: str, context: DecisionContext,
                    text: str) -> FinalizationRequest:
        if type(text) is not str:
            raise DomainInvariantError("MOTION_CONTENT_MISMATCH")
        try:
            motion_digest = content_digest(text.encode("utf-8"))
        except UnicodeError as exc:
            raise DomainInvariantError("MOTION_CONTENT_MISMATCH") from exc
        return cls.bound_to(request_id, session_id, context, motion_digest)


def _require_sha256(value: Digest) -> None:
    if type(value) is not Digest or value != Digest.sha256(value):
        raise DomainInvariantError("INVALID_FINALIZATION_REQUEST")


@dataclass(frozen=True, slots=True)
class RejectionFinalizationRequest:
    request_id: str
    command_digest: Digest
    decision_receipt_digest: Digest

    def __post_init__(self) -> None:
        require_identifier(self.request_id)
        _require_sha256(self.command_digest)
        _require_sha256(self.decision_receipt_digest)

    @classmethod
    def bound_to(
        cls, request_id: str, session_id: str, context_digest: Digest,
        motion_digest: Digest, decision_receipt_digest: Digest,
    ) -> RejectionFinalizationRequest:
        require_identifier(session_id)
        for digest in (context_digest, motion_digest, decision_receipt_digest):
            _require_sha256(digest)
        return cls(request_id, content_digest(canonical_bytes({
            "schema": "oegov-finalization-command-v2", "kind": "CLOSE_REJECTED",
            "request_id": request_id, "session_id": session_id,
            "context_digest": context_digest.value, "motion_digest": motion_digest.value,
            "decision_receipt_digest": decision_receipt_digest.value,
        })), decision_receipt_digest)

    @classmethod
    def for_command(
        cls, request_id: str, session_id: str, context_digest: Digest,
        motion_text: str, decision_receipt_digest: Digest,
    ) -> RejectionFinalizationRequest:
        if type(motion_text) is not str:
            raise DomainInvariantError("MOTION_CONTENT_MISMATCH")
        try:
            motion_digest = content_digest(motion_text.encode("utf-8"))
        except UnicodeError as exc:
            raise DomainInvariantError("MOTION_CONTENT_MISMATCH") from exc
        return cls.bound_to(request_id, session_id, context_digest, motion_digest,
                            decision_receipt_digest)


@dataclass(frozen=True, slots=True)
class NoQuorumFinalizationRequest:
    """Version-three closure identity; approval and rejection command formats stay unchanged."""

    request_id: str
    command_digest: Digest
    decision_receipt_digest: Digest

    def __post_init__(self) -> None:
        require_identifier(self.request_id)
        _require_sha256(self.command_digest)
        _require_sha256(self.decision_receipt_digest)

    @classmethod
    def bound_to(
        cls, request_id: str, session_id: str, context_digest: Digest,
        motion_digest: Digest, decision_receipt_digest: Digest,
    ) -> NoQuorumFinalizationRequest:
        require_identifier(session_id)
        for digest in (context_digest, motion_digest, decision_receipt_digest):
            _require_sha256(digest)
        return cls(request_id, content_digest(canonical_bytes({
            "schema": "oegov-finalization-command-v3", "kind": "CLOSE_NO_QUORUM",
            "request_id": request_id, "session_id": session_id,
            "context_digest": context_digest.value, "motion_digest": motion_digest.value,
            "decision_receipt_digest": decision_receipt_digest.value,
        })), decision_receipt_digest)

    @classmethod
    def for_command(
        cls, request_id: str, session_id: str, context_digest: Digest,
        motion_text: str, decision_receipt_digest: Digest,
    ) -> NoQuorumFinalizationRequest:
        if type(motion_text) is not str:
            raise DomainInvariantError("MOTION_CONTENT_MISMATCH")
        try:
            motion_digest = content_digest(motion_text.encode("utf-8"))
        except UnicodeError as exc:
            raise DomainInvariantError("MOTION_CONTENT_MISMATCH") from exc
        return cls.bound_to(request_id, session_id, context_digest, motion_digest,
                            decision_receipt_digest)
