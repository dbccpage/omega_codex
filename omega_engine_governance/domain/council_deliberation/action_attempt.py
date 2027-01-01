"""Source-bound observations of independently authorized attempts. AuthorityEffect: None."""

from __future__ import annotations

import re
from dataclasses import dataclass, replace
from typing import TYPE_CHECKING, Protocol

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_incident import (
    QueuedHaltIncident,
)
from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltRequest,
)
from omega_engine_governance.domain.blackrod_enforcement.task_observation import (
    TaskObservation,
    matches_scope,
    observed_cancellation_matches,
)
from omega_engine_governance.domain.council_deliberation.decision import (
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

MAX_ACTION_ATTEMPTS = 128
COMMAND_SCHEMA = "oegov-action-attempt-command-v1"
RECORD_SCHEMA = "oegov-action-attempt-record-v1"
BINDING_SCHEMA = "oegov-action-attempt-binding-v1"


def _digest(value: Digest) -> None:
    if type(value) is not Digest or type(value.value) is not str or re.fullmatch(r"[0-9a-f]{64}", value.value) is None:
        raise DomainInvariantError("INVALID_ACTION_ATTEMPT")
    Digest.sha256(value)


def _revision(value: int) -> None:
    if type(value) is not int or not 1 <= value <= (1 << 63) - 1:
        raise DomainInvariantError("INVALID_ACTION_ATTEMPT")


@dataclass(frozen=True, slots=True)
class ActionAttemptCommand:
    action_id: str
    attempt_id: str
    proposal_command_digest: Digest
    owner_response_digest: Digest
    downstream_request_id: str
    downstream_request_digest: str
    expected_incident_revision: int

    def __post_init__(self) -> None:
        try:
            require_identifier(self.action_id)
            require_identifier(self.attempt_id)
            if type(self.downstream_request_id) is not str or re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._:-]{0,127}", self.downstream_request_id) is None:
                raise DomainInvariantError("INVALID_ACTION_ATTEMPT")
            _digest(self.proposal_command_digest)
            _digest(self.owner_response_digest)
            _revision(self.expected_incident_revision)
            if type(self.downstream_request_digest) is not str or re.fullmatch(r"sha256:[0-9a-f]{64}", self.downstream_request_digest) is None:
                raise DomainInvariantError("INVALID_ACTION_ATTEMPT")
        except DomainInvariantError as exc:
            raise DomainInvariantError("INVALID_ACTION_ATTEMPT") from exc

    def to_payload(self) -> dict:
        return {"action_id": self.action_id, "attempt_id": self.attempt_id,
                "proposal_command_digest": self.proposal_command_digest.value,
                "owner_response_digest": self.owner_response_digest.value,
                "downstream_request_id": self.downstream_request_id,
                "downstream_request_digest": self.downstream_request_digest,
                "expected_incident_revision": self.expected_incident_revision}

    def digest(self, session_id: str, context_digest: Digest, request_id: str,
               expected_storage_revision: int) -> Digest:
        self.__post_init__()
        require_identifier(session_id)
        require_identifier(request_id)
        _digest(context_digest)
        _revision(expected_storage_revision)
        return content_digest(canonical_bytes({"schema": COMMAND_SCHEMA, "session_id": session_id,
            "context_digest": context_digest.value, "request_id": request_id,
            "expected_storage_revision": expected_storage_revision, **self.to_payload()}))


class IActionAttemptIncidentReader(Protocol):
    """Read retained downstream history; this boundary has no dispatch or reconciliation."""

    def get(self, request_id: str) -> QueuedHaltIncident | None: ...


@dataclass(frozen=True, slots=True)
class ActionAttemptRecord:
    sequence: int
    request_id: str
    expected_storage_revision: int
    command: ActionAttemptCommand
    command_digest: Digest
    incident: QueuedHaltIncident
    readback: TaskObservation
    result: str
    record_digest: Digest

    def __post_init__(self) -> None:
        if type(self.sequence) is not int or not 1 <= self.sequence <= MAX_ACTION_ATTEMPTS:
            raise DomainInvariantError("INVALID_ACTION_ATTEMPT_HISTORY")
        require_identifier(self.request_id)
        _revision(self.expected_storage_revision)
        _digest(self.command_digest)
        _digest(self.record_digest)
        if type(self.command) is not ActionAttemptCommand:
            raise DomainInvariantError("INVALID_ACTION_ATTEMPT_HISTORY")
        self.command.__post_init__()
        if type(self.result) is not str or self.result not in ("OBSERVED_QUEUED_CANCELLATION", "UNCONFIRMED"):
            raise DomainInvariantError("INVALID_ACTION_ATTEMPT_HISTORY")

    def to_payload(self) -> dict:
        return {"sequence": self.sequence, "request_id": self.request_id,
                "expected_storage_revision": self.expected_storage_revision,
                "command": self.command.to_payload(), "command_digest": self.command_digest.value,
                "incident": self.incident.to_payload(), "readback": self.readback.to_payload(),
                "result": self.result, "record_digest": self.record_digest.value}


def _source(session: DeliberationSession, action_id: str):
    proposal = next((p for p in session.action_proposals if p.command.action_id == action_id), None)
    if proposal is None:
        raise DomainInvariantError("ACTION_ATTEMPT_PROPOSAL_REQUIRED")
    owner = next((r for r in session.action_owner_responses if r.response.action_id == action_id), None)
    if owner is None or owner.response.response != "ACCEPT":
        raise DomainInvariantError("ACTION_ATTEMPT_ACCEPTANCE_REQUIRED")
    return proposal, owner


def _command_source(session: DeliberationSession, command: ActionAttemptCommand, context_digest: Digest) -> None:
    if session.decision is None or context_digest != session.decision.context.digest:
        raise DomainInvariantError("ACTION_ATTEMPT_CONTEXT_MISMATCH")
    proposal, owner = _source(session, command.action_id)
    if proposal.command_digest != command.proposal_command_digest:
        raise DomainInvariantError("ACTION_ATTEMPT_PROPOSAL_MISMATCH")
    if owner.response_digest != command.owner_response_digest:
        raise DomainInvariantError("ACTION_ATTEMPT_ACCEPTANCE_MISMATCH")


def action_attempt_binding_payload(session: DeliberationSession, action_id: str, attempt_id: str,
                                   request: QueuedHaltRequest) -> dict:
    """Prepare source evidence before signing; exclude evidence_digest to avoid a cycle."""
    session.validate_action_owner_responses()
    return _binding_payload(session, action_id, attempt_id, request)


def _binding_payload(session: DeliberationSession, action_id: str, attempt_id: str,
                     request: QueuedHaltRequest) -> dict:
    require_identifier(action_id)
    require_identifier(attempt_id)
    if type(request) is not QueuedHaltRequest:
        raise DomainInvariantError("INVALID_ACTION_ATTEMPT")
    request.__post_init__()
    proposal, owner = _source(session, action_id)
    if request.principal_id != owner.response.principal_id:
        raise DomainInvariantError("ACTION_ATTEMPT_PRINCIPAL_MISMATCH")
    return {"schema": BINDING_SCHEMA, "session_id": session.id.value,
            "context_digest": session.decision.context.digest.value,
            "source_receipt_digest": proposal.source_receipt_digest.value,
            "action_id": action_id, "proposal_command_digest": proposal.command_digest.value,
            "owner_response_digest": owner.response_digest.value, "attempt_id": attempt_id,
            "queued_halt_request": {key: value for key, value in request.signing_payload().items()
                                    if key != "evidence_digest"}}


def _validate_snapshots(incident: QueuedHaltIncident, readback: TaskObservation) -> None:
    try:
        if type(incident) is not QueuedHaltIncident or type(readback) is not TaskObservation:
            raise ValueError("Exact downstream snapshots required")
        incident.request.__post_init__()
        incident.mandate.__post_init__()
        incident.before.__post_init__()
        if incident.after is not None:
            incident.after.__post_init__()
        incident.__post_init__()
        readback.__post_init__()
    except (ValueError, TypeError, AttributeError, KeyError) as exc:
        raise DomainInvariantError("INVALID_ACTION_ATTEMPT") from exc


def _observed_result(session: DeliberationSession, command: ActionAttemptCommand,
                     incident: QueuedHaltIncident, readback: TaskObservation) -> str:
    _validate_snapshots(incident, readback)
    request = incident.request
    if (request.request_id != command.downstream_request_id
            or request.canonical_digest != command.downstream_request_digest
            or incident.revision != command.expected_incident_revision):
        raise DomainInvariantError("ACTION_ATTEMPT_INCIDENT_MISMATCH")
    binding = _binding_payload(session, command.action_id, command.attempt_id, request)
    if request.evidence_digest != "sha256:" + content_digest(canonical_bytes(binding)).value:
        raise DomainInvariantError("ACTION_ATTEMPT_BINDING_MISMATCH")
    if (not matches_scope(readback, request, incident.mandate)
            or readback.prefix_tip != incident.before.chain_tip):
        raise DomainInvariantError("ACTION_ATTEMPT_READBACK_MISMATCH")
    return "OBSERVED_QUEUED_CANCELLATION" if observed_cancellation_matches(
        incident.before, readback, request, incident.mandate,
    ) else "UNCONFIRMED"


def _identity(command: ActionAttemptCommand) -> dict:
    return {key: value for key, value in command.to_payload().items() if key != "expected_incident_revision"}


def _record_digest(session: DeliberationSession, payload: dict) -> Digest:
    return content_digest(canonical_bytes({"schema": RECORD_SCHEMA, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value,
        **{key: value for key, value in payload.items() if key != "record_digest"}}))


def _validate_record(session: DeliberationSession, record: ActionAttemptRecord, sequence: int,
                     previous_revision: int, target_revision: int) -> None:
    if type(record) is not ActionAttemptRecord:
        raise DomainInvariantError("INVALID_ACTION_ATTEMPT_HISTORY")
    record.__post_init__()
    context = session.decision.context.digest
    _command_source(session, record.command, context)
    _, owner = _source(session, record.command.action_id)
    if (record.sequence != sequence or not previous_revision < record.expected_storage_revision < target_revision
            or record.expected_storage_revision <= owner.response.expected_storage_revision
            or record.command_digest != record.command.digest(session.id.value, context, record.request_id,
                                                               record.expected_storage_revision)
            or record.result != _observed_result(session, record.command, record.incident, record.readback)
            or record.record_digest != _record_digest(session, record.to_payload())):
        raise DomainInvariantError("INVALID_ACTION_ATTEMPT_HISTORY")


def validate_action_attempts(session: DeliberationSession, *, target_revision: int | None = None) -> None:
    try:
        session.validate_action_owner_responses(target_revision=target_revision)
        records = session.action_attempts
        if type(records) is not tuple or len(records) > MAX_ACTION_ATTEMPTS:
            raise DomainInvariantError("INVALID_ACTION_ATTEMPT_HISTORY")
        if not records:
            return
        target = session.storage_revision if target_revision is None else target_revision
        _revision(target)
        requests, identities = set(), {}
        previous_revision = 0
        for sequence, record in enumerate(records, 1):
            _validate_record(session, record, sequence, previous_revision, target)
            identity = _identity(record.command)
            if record.request_id in requests or identities.get(record.command.attempt_id, identity) != identity:
                raise DomainInvariantError("INVALID_ACTION_ATTEMPT_HISTORY")
            requests.add(record.request_id)
            identities[record.command.attempt_id] = identity
            previous_revision = record.expected_storage_revision
    except (ValueError, TypeError, AttributeError, KeyError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_ACTION_ATTEMPT_HISTORY") from exc


def check_action_attempt(session: DeliberationSession, command: ActionAttemptCommand, *, request_id: str,
                         expected_storage_revision: int, context_digest: Digest) -> bool:
    session.validate_action_reviews()
    if type(command) is not ActionAttemptCommand:
        raise DomainInvariantError("INVALID_ACTION_ATTEMPT")
    digest = command.digest(session.id.value, context_digest, request_id, expected_storage_revision)
    existing = next((r for r in session.action_attempts if r.request_id == request_id), None)
    if existing is not None:
        if existing.command_digest != digest:
            raise DomainInvariantError("ACTION_ATTEMPT_REQUEST_CONFLICT")
        return False
    if any(record.command.action_id == command.action_id and record.command.disposition == "CLOSE"
           for record in session.action_reviews):
        raise DomainInvariantError("ACTION_REVIEW_CLOSED")
    _command_source(session, command, context_digest)
    if expected_storage_revision != session.storage_revision:
        raise DomainInvariantError("SESSION_REVISION_CONFLICT")
    previous = next((r for r in session.action_attempts if r.command.attempt_id == command.attempt_id), None)
    if previous is not None and _identity(previous.command) != _identity(command):
        raise DomainInvariantError("ACTION_ATTEMPT_ID_CONFLICT")
    if len(session.action_attempts) == MAX_ACTION_ATTEMPTS:
        raise DomainInvariantError("ACTION_ATTEMPT_LIMIT")
    session.next_storage_revision()
    return True


def record_action_attempt(session: DeliberationSession, command: ActionAttemptCommand, *, request_id: str,
                          expected_storage_revision: int, context_digest: Digest,
                          incident: QueuedHaltIncident, readback: TaskObservation) -> bool:
    if not check_action_attempt(session, command, request_id=request_id,
            expected_storage_revision=expected_storage_revision, context_digest=context_digest):
        return False
    result = _observed_result(session, command, incident, readback)
    record = ActionAttemptRecord(len(session.action_attempts) + 1, request_id, expected_storage_revision,
        command, command.digest(session.id.value, context_digest, request_id, expected_storage_revision),
        incident, readback, result, Digest.sha256("0" * 64))
    session.action_attempts += (replace(record, record_digest=_record_digest(session, record.to_payload())),)
    return True
