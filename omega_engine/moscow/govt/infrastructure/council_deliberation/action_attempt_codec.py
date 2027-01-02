"""Canonical action-attempt snapshots from configured readback. AuthorityEffect: None."""

from __future__ import annotations

import json
import re
from copy import copy

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_incident import (
    QueuedHaltIncident,
)
from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltMandate,
    QueuedHaltRequest,
)
from omega_engine_governance.domain.blackrod_enforcement.task_observation import TaskObservation
from omega_engine_governance.domain.council_deliberation.action_attempt import (
    MAX_ACTION_ATTEMPTS,
    ActionAttemptCommand,
    ActionAttemptRecord,
    validate_action_attempts,
)
from omega_engine_governance.domain.council_deliberation.decision import canonical_bytes
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-action-attempts-v1"
_COMMAND_FIELDS = {"action_id", "attempt_id", "proposal_command_digest", "owner_response_digest",
                   "downstream_request_id", "downstream_request_digest", "expected_incident_revision"}
_RECORD_FIELDS = {"sequence", "request_id", "expected_storage_revision", "command", "command_digest",
                  "incident", "readback", "result", "record_digest"}
_INCIDENT_FIELDS = {"request", "mandate", "before", "status", "revision", "after", "residual_code",
                    "created_at", "updated_at", "authority_effect"}


def encode_action_attempts(session: DeliberationSession, *, target_revision: int) -> str:
    validate_action_attempts(session, target_revision=target_revision)
    return canonical_bytes({"schema": SCHEMA, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value if session.decision else None,
        "entries": [record.to_payload() for record in session.action_attempts]}).decode()


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate action attempt JSON key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite action attempt JSON value")


def _digest(value: str) -> Digest:
    if type(value) is not str or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise ValueError("Invalid action attempt digest")
    return Digest.sha256(value)


def _command(payload: dict) -> ActionAttemptCommand:
    if type(payload) is not dict or set(payload) != _COMMAND_FIELDS:
        raise ValueError("Invalid action attempt command fields")
    values = dict(payload)
    values["proposal_command_digest"] = _digest(values["proposal_command_digest"])
    values["owner_response_digest"] = _digest(values["owner_response_digest"])
    return ActionAttemptCommand(**values)


def _incident(payload: dict) -> QueuedHaltIncident:
    if type(payload) is not dict or set(payload) != _INCIDENT_FIELDS or payload["authority_effect"] != "None":
        raise ValueError("Invalid action attempt incident fields")
    return QueuedHaltIncident(
        request=QueuedHaltRequest.from_payload(payload["request"]),
        mandate=QueuedHaltMandate.from_payload(payload["mandate"]),
        before=TaskObservation.from_payload(payload["before"]), status=payload["status"],
        revision=payload["revision"],
        after=None if payload["after"] is None else TaskObservation.from_payload(payload["after"]),
        residual_code=payload["residual_code"], created_at=payload["created_at"], updated_at=payload["updated_at"],
    )


def _record(payload: dict) -> ActionAttemptRecord:
    if type(payload) is not dict or set(payload) != _RECORD_FIELDS:
        raise ValueError("Invalid action attempt record fields")
    return ActionAttemptRecord(payload["sequence"], payload["request_id"], payload["expected_storage_revision"],
        _command(payload["command"]), _digest(payload["command_digest"]), _incident(payload["incident"]),
        TaskObservation.from_payload(payload["readback"]), payload["result"], _digest(payload["record_digest"]))


def decode_action_attempts(raw: str | None, session: DeliberationSession) -> tuple[ActionAttemptRecord, ...]:
    if raw is None:
        return ()
    try:
        if type(raw) is not str:
            raise ValueError("Action attempt JSON text required")
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        context_digest = session.decision.context.digest.value if session.decision else None
        if (type(payload) is not dict or set(payload) != {"schema", "session_id", "context_digest", "entries"}
                or payload["schema"] != SCHEMA or payload["session_id"] != session.id.value
                or payload["context_digest"] != context_digest or type(payload["entries"]) is not list
                or len(payload["entries"]) > MAX_ACTION_ATTEMPTS or canonical_bytes(payload).decode() != raw):
            raise ValueError("Invalid action attempt envelope")
        records = tuple(_record(entry) for entry in payload["entries"])
        candidate = copy(session)
        candidate.action_attempts = records
        validate_action_attempts(candidate)
        return records
    except (ValueError, TypeError, AttributeError, KeyError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_STORED_ACTION_ATTEMPTS") from exc


def action_attempts_view(session: DeliberationSession) -> dict:
    validate_action_attempts(session)
    return {"provenance": "CONFIGURED_DOWNSTREAM_READBACK", "authority_effect": "None",
            "entries": [record.to_payload() for record in session.action_attempts]}
