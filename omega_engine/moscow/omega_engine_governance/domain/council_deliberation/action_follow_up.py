"""Voted child specifications and retained provenance. AuthorityEffect: None."""

from __future__ import annotations

import re
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING

from omega_engine_governance.domain.council_deliberation.council_profile import (
    CouncilProfile,
    motion_digest,
)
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

if TYPE_CHECKING:
    from omega_engine_governance.domain.council_deliberation.deliberation_session import (
        DeliberationSession,
    )


def _digest(value: Digest) -> None:
    if type(value) is not Digest or type(value.value) is not str or re.fullmatch(r"[0-9a-f]{64}", value.value) is None:
        raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_SPEC")


@dataclass(frozen=True, slots=True)
class ActionFollowUpSpec:
    child_session_id: str
    profile_id: str
    profile_digest: Digest
    topic: str
    motion_id: str
    motion_revision: int
    motion_text: str
    evidence_digest: Digest

    def __post_init__(self) -> None:
        try:
            for value in (self.child_session_id, self.profile_id, self.motion_id):
                require_identifier(value)
            _digest(self.profile_digest)
            _digest(self.evidence_digest)
            if type(self.topic) is not str or not self.topic.strip() or len(self.topic) > 1024:
                raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_SPEC")
            self.topic.encode("utf-8")
            if type(self.motion_revision) is not int or self.motion_revision != 1:
                raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_SPEC")
            motion_digest(self.motion_text)
        except (ValueError, TypeError, AttributeError) as exc:
            raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_SPEC") from exc

    def to_payload(self) -> dict:
        return {"child_session_id": self.child_session_id, "profile_id": self.profile_id,
                "profile_digest": self.profile_digest.value, "topic": self.topic,
                "motion_id": self.motion_id, "motion_revision": self.motion_revision,
                "motion_text": self.motion_text, "evidence_digest": self.evidence_digest.value}

    def context_for(self, profile: CouncilProfile) -> DecisionContext:
        self.__post_init__()
        if type(profile) is not CouncilProfile or profile.profile_id != self.profile_id:
            raise DomainInvariantError("ACTION_FOLLOW_UP_CONTEXT_MISMATCH")
        profile.__post_init__()
        if profile.digest != self.profile_digest:
            raise DomainInvariantError("COUNCIL_PROFILE_CHANGED")
        return profile.context_for(self.motion_id, self.motion_revision, self.motion_text, self.evidence_digest)

    def validate_context(self, context: DecisionContext) -> None:
        self.__post_init__()
        if type(context) is not DecisionContext:
            raise DomainInvariantError("ACTION_FOLLOW_UP_CONTEXT_MISMATCH")
        context.__post_init__()
        for seat in context.seats:
            seat.__post_init__()
        profile = CouncilProfile(self.profile_id, context.council_id, context.roster_revision,
                                 context.seats, context.contract_digest, context.policy_id, context.jurisdiction)
        if (context.appeal_binding is not None or profile.digest != self.profile_digest or context.motion_id != self.motion_id
                or context.motion_revision != self.motion_revision
                or context.motion_digest != motion_digest(self.motion_text)
                or context.evidence_digest != self.evidence_digest):
            raise DomainInvariantError("ACTION_FOLLOW_UP_CONTEXT_MISMATCH")


@dataclass(frozen=True, slots=True)
class ActionFollowUpLink:
    source_session_id: str
    source_context_digest: Digest
    source_receipt_digest: Digest
    action_id: str
    review_request_id: str
    review_record_digest: Digest
    review_session_id: str
    review_context_digest: Digest
    review_receipt_digest: Digest
    child_context_digest: Digest
    follow_up: ActionFollowUpSpec
    link_digest: Digest

    def __post_init__(self) -> None:
        try:
            for value in (self.source_session_id, self.action_id, self.review_request_id, self.review_session_id):
                require_identifier(value)
            for value in (self.source_context_digest, self.source_receipt_digest, self.review_record_digest,
                          self.review_context_digest, self.review_receipt_digest, self.child_context_digest, self.link_digest):
                _digest(value)
            if type(self.follow_up) is not ActionFollowUpSpec:
                raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")
            self.follow_up.__post_init__()
            if len({self.source_session_id, self.review_session_id, self.follow_up.child_session_id}) != 3:
                raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")
        except (ValueError, TypeError, AttributeError) as exc:
            raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK") from exc

    def to_payload(self) -> dict:
        return {"source_session_id": self.source_session_id, "source_context_digest": self.source_context_digest.value,
                "source_receipt_digest": self.source_receipt_digest.value, "action_id": self.action_id,
                "review_request_id": self.review_request_id, "review_record_digest": self.review_record_digest.value,
                "review_session_id": self.review_session_id, "review_context_digest": self.review_context_digest.value,
                "review_receipt_digest": self.review_receipt_digest.value,
                "child_context_digest": self.child_context_digest.value, "follow_up": self.follow_up.to_payload(),
                "link_digest": self.link_digest.value}

    @classmethod
    def bound_to(cls, *, source_session_id: str, source_context_digest: Digest, source_receipt_digest: Digest,
                 action_id: str, review_request_id: str, review_record_digest: Digest, review_session_id: str,
                 review_context_digest: Digest, review_receipt_digest: Digest, child_context_digest: Digest,
                 follow_up: ActionFollowUpSpec) -> ActionFollowUpLink:
        candidate = cls(source_session_id, source_context_digest, source_receipt_digest, action_id,
                        review_request_id, review_record_digest, review_session_id, review_context_digest,
                        review_receipt_digest, child_context_digest, follow_up, Digest.sha256("0" * 64))
        return replace(candidate, link_digest=candidate._digest())

    def _digest(self) -> Digest:
        return content_digest(canonical_bytes({"schema": "oegov-action-follow-up-link-v1",
            **{key: value for key, value in self.to_payload().items() if key != "link_digest"}}))

    def validate_for(self, child_session_id: str, context: DecisionContext, topic: str, motion_text: str) -> None:
        self.__post_init__()
        self.follow_up.validate_context(context)
        if (self.follow_up.child_session_id != child_session_id or self.child_context_digest != context.digest
                or self.follow_up.topic != topic or self.follow_up.motion_text != motion_text
                or self.link_digest != self._digest()):
            raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")


def follow_up_link_for_review(source: DeliberationSession, record) -> ActionFollowUpLink:
    """Build from an already validated review; avoid recursively revalidating provisional histories."""
    command = record.command
    if command.disposition != "FOLLOW_UP" or record.child_context is None:
        raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")
    return ActionFollowUpLink.bound_to(
        source_session_id=source.id.value, source_context_digest=source.decision.context.digest,
        source_receipt_digest=source.decree.evidence_digest, action_id=command.action_id,
        review_request_id=record.request_id, review_record_digest=record.record_digest,
        review_session_id=command.review_session_id, review_context_digest=command.review_context_digest,
        review_receipt_digest=command.review_receipt_digest, child_context_digest=record.child_context.digest,
        follow_up=command.follow_up,
    )


def validate_follow_up_pair(source: DeliberationSession, child: DeliberationSession) -> None:
    source.validate_action_reviews(target_revision=source.next_storage_revision())
    child.next_storage_revision()
    child.validate_action_follow_up()
    if not source.action_reviews or child.storage_revision != 0:
        raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")
    record = source.action_reviews[-1]
    if (record.expected_storage_revision != source.storage_revision
            or child.action_follow_up_link != follow_up_link_for_review(source, record)):
        raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")
    _validate_fresh_child(child)


def _validate_fresh_child(child: DeliberationSession) -> None:
    if (child.status != "CONVENED" or child.decision.ballots or child.decree is not None
            or child.finalization_request is not None or child.blackrod_veto_reason is not None):
        raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")
    fields = ("votes", "woland_interjections", "yeshua_proclamations", "divine_revelations", "anomalon_postcards",
              "observation_requests", "observation_entries", "observation_legacy_counts", "observation_legacy_request_ids",
              "attendance_reports", "fixture_observations", "action_proposals", "action_owner_responses",
              "action_attempts", "action_reviews", "statements")
    if any(getattr(child, name) for name in fields):
        raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_LINK")
