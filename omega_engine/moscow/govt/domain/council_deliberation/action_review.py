"""Retained council review of a bounded action observation. AuthorityEffect: None."""

from __future__ import annotations

import re
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING

from omega_engine_governance.domain.council_deliberation.action_follow_up import ActionFollowUpSpec
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    DecisionContext,
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.council_deliberation.finalization_request import (
    FinalizationRequest,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

if TYPE_CHECKING:
    from omega_engine_governance.domain.council_deliberation.deliberation_session import (
        DeliberationSession,
    )

MAX_ACTION_REVIEWS = 128
COMMAND_SCHEMA = "oegov-action-review-command-v1"
RECORD_SCHEMA = "oegov-action-review-record-v1"
MOTION_SCHEMA = "oegov-action-review-motion-v1"


def _digest(value: Digest) -> None:
    if type(value) is not Digest or type(value.value) is not str or re.fullmatch(r"[0-9a-f]{64}", value.value) is None:
        raise DomainInvariantError("INVALID_ACTION_REVIEW")
    Digest.sha256(value)


def _revision(value: int) -> None:
    if type(value) is not int or not 1 <= value < (1 << 63):
        raise DomainInvariantError("INVALID_ACTION_REVIEW")


def _reason(value: str) -> None:
    try:
        if type(value) is not str or not value.strip() or len(value.encode("utf-8")) > 4096:
            raise DomainInvariantError("INVALID_ACTION_REVIEW")
    except UnicodeError as exc:
        raise DomainInvariantError("INVALID_ACTION_REVIEW") from exc


@dataclass(frozen=True, slots=True)
class ActionReviewCommand:
    action_id: str
    attempt_record_digest: Digest
    disposition: str
    reason: str
    previous_review_digest: Digest | None
    review_session_id: str
    review_context_digest: Digest
    review_receipt_digest: Digest
    expected_review_revision: int
    follow_up: ActionFollowUpSpec | None = None

    def __post_init__(self) -> None:
        require_identifier(self.action_id)
        require_identifier(self.review_session_id)
        for digest in (self.attempt_record_digest, self.review_context_digest, self.review_receipt_digest):
            _digest(digest)
        if self.previous_review_digest is not None:
            _digest(self.previous_review_digest)
        _revision(self.expected_review_revision)
        if type(self.disposition) is not str or self.disposition not in ("CLOSE", "DEFER", "FOLLOW_UP"):
            raise DomainInvariantError("INVALID_ACTION_REVIEW")
        _reason(self.reason)
        self._validate_follow_up()

    def _validate_follow_up(self) -> None:
        if self.disposition == "FOLLOW_UP":
            if type(self.follow_up) is not ActionFollowUpSpec:
                raise DomainInvariantError("INVALID_ACTION_REVIEW")
            self.follow_up.__post_init__()
            if self.follow_up.child_session_id == self.review_session_id:
                raise DomainInvariantError("INVALID_ACTION_REVIEW")
        elif self.follow_up is not None:
            raise DomainInvariantError("INVALID_ACTION_REVIEW")

    def to_payload(self) -> dict:
        payload = {"action_id": self.action_id, "attempt_record_digest": self.attempt_record_digest.value,
                "disposition": self.disposition, "reason": self.reason,
                "previous_review_digest": None if self.previous_review_digest is None else self.previous_review_digest.value,
                "review_session_id": self.review_session_id, "review_context_digest": self.review_context_digest.value,
                "review_receipt_digest": self.review_receipt_digest.value, "expected_review_revision": self.expected_review_revision}
        if self.follow_up is not None:
            payload["follow_up"] = self.follow_up.to_payload()
        return payload

    def digest(self, session_id: str, context_digest: Digest, request_id: str,
               expected_storage_revision: int) -> Digest:
        self.__post_init__()
        require_identifier(session_id)
        require_identifier(request_id)
        _digest(context_digest)
        _revision(expected_storage_revision)
        schema = "oegov-action-review-command-v2" if self.disposition == "FOLLOW_UP" else COMMAND_SCHEMA
        return content_digest(canonical_bytes({"schema": schema, "session_id": session_id,
            "context_digest": context_digest.value, "request_id": request_id,
            "expected_storage_revision": expected_storage_revision, **self.to_payload()}))


def _validate_decision(decision: CouncilDecision, session_id: str) -> None:
    if type(decision) is not CouncilDecision:
        raise DomainInvariantError("INVALID_ACTION_REVIEW_SNAPSHOT")
    decision.context.__post_init__()
    if decision.context.appeal_binding is not None:
        raise DomainInvariantError("APPEAL_ACTION_REVIEW_UNAVAILABLE")
    for seat in decision.context.seats:
        seat.__post_init__()
    for ballot in decision.ballots:
        ballot.__post_init__()
        if ballot.session_id != session_id:
            raise DomainInvariantError("INVALID_ACTION_REVIEW_SNAPSHOT")
    decision.__post_init__()


@dataclass(frozen=True, slots=True)
class CouncilReviewSnapshot:
    session_id: str
    storage_revision: int
    decision: CouncilDecision
    motion_text: str
    finalization_request: FinalizationRequest
    receipt_digest: Digest

    def __post_init__(self) -> None:
        try:
            require_identifier(self.session_id)
            _revision(self.storage_revision)
            _digest(self.receipt_digest)
            _validate_decision(self.decision, self.session_id)
            if type(self.finalization_request) is not FinalizationRequest or type(self.motion_text) is not str:
                raise DomainInvariantError("INVALID_ACTION_REVIEW_SNAPSHOT")
            self.finalization_request.__post_init__()
            self.decision.validate_decree(self.session_id, self.decision.context.council_id,
                                          self.motion_text, self.receipt_digest)
            if self.finalization_request != FinalizationRequest.for_command(
                self.finalization_request.request_id, self.session_id, self.decision.context, self.motion_text,
            ):
                raise DomainInvariantError("INVALID_ACTION_REVIEW_SNAPSHOT")
        except (ValueError, TypeError, AttributeError, KeyError) as exc:
            raise DomainInvariantError("INVALID_ACTION_REVIEW_SNAPSHOT") from exc

    @classmethod
    def from_session(cls, session: DeliberationSession) -> CouncilReviewSnapshot:
        try:
            session.validate_finalization_request()
            session.validate_motion()
            if (session.status != SessionStatus.RESOLVED or session.decree is None
                    or session.decision is None or type(session.finalization_request) is not FinalizationRequest
                    or session.motion_text != session.decree.decree_text
                    or session.council_name != session.decision.context.council_id):
                raise DomainInvariantError("INVALID_ACTION_REVIEW_SNAPSHOT")
            return cls(session.id.value, session.storage_revision, session.decision, session.motion_text,
                       session.finalization_request, session.decree.evidence_digest)
        except (ValueError, TypeError, AttributeError, KeyError) as exc:
            raise DomainInvariantError("INVALID_ACTION_REVIEW_SNAPSHOT") from exc

    def to_payload(self) -> dict:
        return {"session_id": self.session_id, "storage_revision": self.storage_revision,
                "decision": {"context": self.decision.context.to_payload(), "context_digest": self.decision.context.digest.value,
                             "ballots": [ballot.to_payload() for ballot in self.decision.ballots]},
                "motion_text": self.motion_text,
                "finalization_request": {"request_id": self.finalization_request.request_id,
                                         "command_digest": self.finalization_request.command_digest.value},
                "receipt_digest": self.receipt_digest.value, "authority_effect": "None"}


@dataclass(frozen=True, slots=True)
class ActionReviewRecord:
    sequence: int
    request_id: str
    expected_storage_revision: int
    command: ActionReviewCommand
    command_digest: Digest
    review_snapshot: CouncilReviewSnapshot
    record_digest: Digest
    child_context: DecisionContext | None = None

    def __post_init__(self) -> None:
        if type(self.sequence) is not int or not 1 <= self.sequence <= MAX_ACTION_REVIEWS:
            raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")
        require_identifier(self.request_id)
        _revision(self.expected_storage_revision)
        _digest(self.command_digest)
        _digest(self.record_digest)
        if type(self.command) is not ActionReviewCommand or type(self.review_snapshot) is not CouncilReviewSnapshot:
            raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")
        self.command.__post_init__()
        self.review_snapshot.__post_init__()
        if self.command.disposition == "FOLLOW_UP":
            self.command.follow_up.validate_context(self.child_context)
        elif self.child_context is not None:
            raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")

    def to_payload(self) -> dict:
        payload = {"sequence": self.sequence, "request_id": self.request_id,
                "expected_storage_revision": self.expected_storage_revision, "command": self.command.to_payload(),
                "command_digest": self.command_digest.value, "review_snapshot": self.review_snapshot.to_payload(),
                "record_digest": self.record_digest.value}
        if self.child_context is not None:
            payload["child_context"] = self.child_context.to_payload()
        return payload


def _source(session: DeliberationSession, command: ActionReviewCommand, cutoff: int):
    proposal = next((p for p in session.action_proposals if p.command.action_id == command.action_id), None)
    owner = next((r for r in session.action_owner_responses if r.response.action_id == command.action_id), None)
    attempts = [r for r in session.action_attempts
                if r.command.action_id == command.action_id and r.expected_storage_revision < cutoff]
    if proposal is None or owner is None or owner.response.response != "ACCEPT" or not attempts:
        raise DomainInvariantError("ACTION_REVIEW_SOURCE_REQUIRED")
    if attempts[-1].record_digest != command.attempt_record_digest:
        raise DomainInvariantError("ACTION_REVIEW_ATTEMPT_MISMATCH")
    if command.disposition == "CLOSE" and attempts[-1].result != "OBSERVED_QUEUED_CANCELLATION":
        raise DomainInvariantError("ACTION_REVIEW_CLOSE_REQUIRES_OBSERVATION")
    return proposal, owner


def _predecessor(command: ActionReviewCommand, previous: ActionReviewRecord | None) -> None:
    if previous is not None and previous.command.disposition == "CLOSE":
        raise DomainInvariantError("ACTION_REVIEW_CLOSED")
    expected = previous.record_digest if previous else None
    if command.previous_review_digest != expected:
        raise DomainInvariantError("ACTION_REVIEW_PREDECESSOR_CONFLICT")


def _motion_payload(session: DeliberationSession, command: ActionReviewCommand, cutoff: int) -> dict:
    proposal, owner = _source(session, command, cutoff)
    payload = {"schema": MOTION_SCHEMA, "source_session_id": session.id.value,
            "source_context_digest": session.decision.context.digest.value,
            "source_receipt_digest": proposal.source_receipt_digest.value, "action_id": command.action_id,
            "proposal_command_digest": proposal.command_digest.value, "owner_response_digest": owner.response_digest.value,
            "attempt_record_digest": command.attempt_record_digest.value,
            "previous_review_digest": None if command.previous_review_digest is None else command.previous_review_digest.value,
            "disposition": command.disposition, "reason": command.reason}
    if command.follow_up is not None:
        if command.follow_up.child_session_id == session.id.value:
            raise DomainInvariantError("INVALID_ACTION_FOLLOW_UP_SPEC")
        payload.update(schema="oegov-action-review-motion-v2", follow_up=command.follow_up.to_payload())
    if len(canonical_bytes(payload)) > 65536:
        raise DomainInvariantError("ACTION_REVIEW_MOTION_TOO_LARGE")
    return payload


def action_review_motion_payload(session: DeliberationSession, command: ActionReviewCommand) -> dict:
    """Prepare the exact motion before a review exists; snapshot pointer fields are not bound here."""
    validate_action_reviews(session)
    if type(command) is not ActionReviewCommand:
        raise DomainInvariantError("INVALID_ACTION_REVIEW")
    command.__post_init__()
    previous = next((r for r in reversed(session.action_reviews) if r.command.action_id == command.action_id), None)
    _predecessor(command, previous)
    return _motion_payload(session, command, session.storage_revision)


def _validate_snapshot(session: DeliberationSession, command: ActionReviewCommand,
                       snapshot: CouncilReviewSnapshot, cutoff: int) -> None:
    if type(snapshot) is not CouncilReviewSnapshot:
        raise DomainInvariantError("INVALID_ACTION_REVIEW_SNAPSHOT")
    snapshot.__post_init__()
    context = snapshot.decision.context
    source_context = session.decision.context
    if (snapshot.session_id == session.id.value or snapshot.session_id != command.review_session_id
            or snapshot.storage_revision != command.expected_review_revision
            or context.digest != command.review_context_digest or snapshot.receipt_digest != command.review_receipt_digest
            or (context.council_id, context.contract_digest, context.policy_id, context.jurisdiction)
            != (source_context.council_id, source_context.contract_digest, source_context.policy_id, source_context.jurisdiction)):
        raise DomainInvariantError("ACTION_REVIEW_SNAPSHOT_MISMATCH")
    if (context.evidence_digest != command.attempt_record_digest
            or snapshot.motion_text != canonical_bytes(_motion_payload(session, command, cutoff)).decode()):
        raise DomainInvariantError("ACTION_REVIEW_MOTION_MISMATCH")
    _, owner = _source(session, command, cutoff)
    if any(ballot.principal_id == owner.response.principal_id for ballot in snapshot.decision.ballots):
        raise DomainInvariantError("ACTION_REVIEW_PRINCIPAL_CONFLICT")


def _record_digest(session: DeliberationSession, payload: dict) -> Digest:
    schema = "oegov-action-review-record-v2" if payload["command"]["disposition"] == "FOLLOW_UP" else RECORD_SCHEMA
    return content_digest(canonical_bytes({"schema": schema, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value,
        **{key: value for key, value in payload.items() if key != "record_digest"}}))


def _validate_record(session: DeliberationSession, record: ActionReviewRecord, sequence: int,
                     previous_revision: int, target_revision: int, previous: ActionReviewRecord | None) -> None:
    if type(record) is not ActionReviewRecord:
        raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")
    record.__post_init__()
    _predecessor(record.command, previous)
    _validate_snapshot(session, record.command, record.review_snapshot, record.expected_storage_revision)
    _validate_child_context(session, record.command, record.child_context)
    if (record.sequence != sequence or not previous_revision < record.expected_storage_revision < target_revision
            or record.command_digest != record.command.digest(session.id.value, session.decision.context.digest,
                                                               record.request_id, record.expected_storage_revision)
            or record.record_digest != _record_digest(session, record.to_payload())):
        raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")
    if record.command.disposition == "CLOSE" and any(
        attempt.command.action_id == record.command.action_id and attempt.expected_storage_revision >= record.expected_storage_revision
        for attempt in session.action_attempts
    ):
        raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")


def _validate_child_context(session: DeliberationSession, command: ActionReviewCommand,
                            child_context: DecisionContext | None) -> None:
    if command.disposition != "FOLLOW_UP":
        if child_context is not None:
            raise DomainInvariantError("ACTION_FOLLOW_UP_CONTEXT_MISMATCH")
        return
    command.follow_up.validate_context(child_context)
    original = session.decision.context
    if (child_context.council_id, child_context.contract_digest, child_context.policy_id, child_context.jurisdiction) != (
        original.council_id, original.contract_digest, original.policy_id, original.jurisdiction,
    ):
        raise DomainInvariantError("ACTION_FOLLOW_UP_CONTEXT_MISMATCH")


def _unique_follow_up_child(record: ActionReviewRecord, children: set[str]) -> None:
    if record.command.follow_up is None:
        return
    child_id = record.command.follow_up.child_session_id
    if child_id in children:
        raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")
    children.add(child_id)


def validate_action_reviews(session: DeliberationSession, *, target_revision: int | None = None) -> None:
    try:
        session.validate_action_attempts(target_revision=target_revision)
        records = session.action_reviews
        if type(records) is not tuple or len(records) > MAX_ACTION_REVIEWS:
            raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")
        if not records:
            return
        target = session.storage_revision if target_revision is None else target_revision
        _revision(target)
        request_ids, review_sessions, latest = set(), set(), {}
        children = set()
        previous_revision = 0
        for sequence, record in enumerate(records, 1):
            _validate_record(session, record, sequence, previous_revision, target, latest.get(record.command.action_id))
            _unique_follow_up_child(record, children)
            if record.request_id in request_ids or record.command.review_session_id in review_sessions:
                raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY")
            request_ids.add(record.request_id)
            review_sessions.add(record.command.review_session_id)
            latest[record.command.action_id] = record
            previous_revision = record.expected_storage_revision
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_ACTION_REVIEW_HISTORY") from exc


def check_action_review(session: DeliberationSession, command: ActionReviewCommand, *, request_id: str,
                        expected_storage_revision: int, context_digest: Digest) -> bool:
    validate_action_reviews(session)
    if type(command) is not ActionReviewCommand:
        raise DomainInvariantError("INVALID_ACTION_REVIEW")
    digest = command.digest(session.id.value, context_digest, request_id, expected_storage_revision)
    existing = next((r for r in session.action_reviews if r.request_id == request_id), None)
    if existing is not None:
        if existing.command_digest != digest:
            raise DomainInvariantError("ACTION_REVIEW_REQUEST_CONFLICT")
        return False
    _check_fresh(session, command, expected_storage_revision, context_digest)
    return True


def _check_fresh(session: DeliberationSession, command: ActionReviewCommand,
                  expected_storage_revision: int, context_digest: Digest) -> None:
    if session.decision is None or session.decision.context.digest != context_digest:
        raise DomainInvariantError("ACTION_REVIEW_CONTEXT_MISMATCH")
    previous = next((r for r in reversed(session.action_reviews) if r.command.action_id == command.action_id), None)
    _predecessor(command, previous)
    if expected_storage_revision != session.storage_revision:
        raise DomainInvariantError("SESSION_REVISION_CONFLICT")
    _source(session, command, expected_storage_revision)
    _motion_payload(session, command, expected_storage_revision)
    if any(r.command.review_session_id == command.review_session_id for r in session.action_reviews):
        raise DomainInvariantError("ACTION_REVIEW_SESSION_REUSED")
    if len(session.action_reviews) == MAX_ACTION_REVIEWS:
        raise DomainInvariantError("ACTION_REVIEW_LIMIT")
    session.next_storage_revision()


def record_action_review(session: DeliberationSession, command: ActionReviewCommand, *, request_id: str,
                         expected_storage_revision: int, context_digest: Digest,
                         review_snapshot: CouncilReviewSnapshot, child_context: DecisionContext | None = None) -> bool:
    if not check_action_review(session, command, request_id=request_id,
            expected_storage_revision=expected_storage_revision, context_digest=context_digest):
        return False
    _validate_snapshot(session, command, review_snapshot, expected_storage_revision)
    _validate_child_context(session, command, child_context)
    record = ActionReviewRecord(len(session.action_reviews) + 1, request_id, expected_storage_revision,
        command, command.digest(session.id.value, context_digest, request_id, expected_storage_revision),
        review_snapshot, Digest.sha256("0" * 64), child_context)
    session.action_reviews += (replace(record, record_digest=_record_digest(session, record.to_payload())),)
    return True
