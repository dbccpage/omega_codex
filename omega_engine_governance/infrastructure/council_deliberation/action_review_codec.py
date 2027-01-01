"""Canonical retained council-review decisions. AuthorityEffect: None."""

from __future__ import annotations

import json
import re
from copy import copy

from omega_engine_governance.domain.council_deliberation.action_review import (
    MAX_ACTION_REVIEWS,
    ActionReviewCommand,
    ActionReviewRecord,
    CouncilReviewSnapshot,
    validate_action_reviews,
)
from omega_engine_governance.domain.council_deliberation.decision import canonical_bytes
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.finalization_request import (
    FinalizationRequest,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.action_follow_up_codec import (
    decode_follow_up_context,
    decode_follow_up_spec,
)
from omega_engine_governance.infrastructure.council_deliberation.decision_codec import (
    decode_decision,
)

SCHEMA = "oegov-action-reviews-v1"
FOLLOW_UP_SCHEMA = "oegov-action-reviews-v2"
_COMMAND_FIELDS = {"action_id", "attempt_record_digest", "disposition", "reason", "previous_review_digest",
                   "review_session_id", "review_context_digest", "review_receipt_digest", "expected_review_revision"}
_RECORD_FIELDS = {"sequence", "request_id", "expected_storage_revision", "command", "command_digest",
                  "review_snapshot", "record_digest"}
_SNAPSHOT_FIELDS = {"session_id", "storage_revision", "decision", "motion_text", "finalization_request",
                    "receipt_digest", "authority_effect"}


def encode_action_reviews(session: DeliberationSession, *, target_revision: int) -> str:
    validate_action_reviews(session, target_revision=target_revision)
    return canonical_bytes({"schema": _schema(session.action_reviews), "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value if session.decision else None,
        "entries": [record.to_payload() for record in session.action_reviews]}).decode()


def _schema(records: tuple[ActionReviewRecord, ...]) -> str:
    return FOLLOW_UP_SCHEMA if any(record.command.disposition == "FOLLOW_UP" for record in records) else SCHEMA


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate action review JSON key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite action review JSON value")


def _digest(value: str) -> Digest:
    if type(value) is not str or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise ValueError("Invalid action review digest")
    return Digest.sha256(value)


def _command(payload: dict) -> ActionReviewCommand:
    if type(payload) is not dict:
        raise ValueError("Invalid action review command")
    expected = _COMMAND_FIELDS | {"follow_up"} if payload.get("disposition") == "FOLLOW_UP" else _COMMAND_FIELDS
    if set(payload) != expected:
        raise ValueError("Invalid action review command fields")
    values = dict(payload)
    if "follow_up" in values:
        values["follow_up"] = decode_follow_up_spec(values["follow_up"])
    for name in ("attempt_record_digest", "review_context_digest", "review_receipt_digest"):
        values[name] = _digest(values[name])
    if values["previous_review_digest"] is not None:
        values["previous_review_digest"] = _digest(values["previous_review_digest"])
    return ActionReviewCommand(**values)


def _snapshot(payload: dict) -> CouncilReviewSnapshot:
    if type(payload) is not dict or set(payload) != _SNAPSHOT_FIELDS or payload["authority_effect"] != "None":
        raise ValueError("Invalid action review snapshot fields")
    decision = payload["decision"]
    if type(decision) is not dict or set(decision) != {"context", "context_digest", "ballots"}:
        raise ValueError("Invalid action review decision fields")
    approval = payload["finalization_request"]
    if type(approval) is not dict or set(approval) != {"request_id", "command_digest"}:
        raise ValueError("Invalid action review finalization fields")
    schema = decode_follow_up_context(decision["context"]).decision_schema
    decoded = decode_decision(canonical_bytes({"schema": schema, "authority_effect": "None",
        **decision}).decode(), payload["session_id"], decision["context"]["council_id"])
    return CouncilReviewSnapshot(payload["session_id"], payload["storage_revision"], decoded, payload["motion_text"],
        FinalizationRequest(approval["request_id"], _digest(approval["command_digest"])), _digest(payload["receipt_digest"]))


def _record(payload: dict) -> ActionReviewRecord:
    if type(payload) is not dict:
        raise ValueError("Invalid action review record")
    command = _command(payload["command"])
    expected = _RECORD_FIELDS | {"child_context"} if command.disposition == "FOLLOW_UP" else _RECORD_FIELDS
    if set(payload) != expected:
        raise ValueError("Invalid action review record fields")
    return ActionReviewRecord(payload["sequence"], payload["request_id"], payload["expected_storage_revision"],
        command, _digest(payload["command_digest"]), _snapshot(payload["review_snapshot"]),
        _digest(payload["record_digest"]),
        decode_follow_up_context(payload["child_context"]) if command.disposition == "FOLLOW_UP" else None)


def decode_action_reviews(raw: str | None, session: DeliberationSession) -> tuple[ActionReviewRecord, ...]:
    if raw is None:
        return ()
    try:
        if type(raw) is not str:
            raise ValueError("Action review JSON text required")
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        context_digest = session.decision.context.digest.value if session.decision else None
        if (type(payload) is not dict or set(payload) != {"schema", "session_id", "context_digest", "entries"}
                or payload["schema"] not in (SCHEMA, FOLLOW_UP_SCHEMA) or payload["session_id"] != session.id.value
                or payload["context_digest"] != context_digest or type(payload["entries"]) is not list
                or len(payload["entries"]) > MAX_ACTION_REVIEWS or canonical_bytes(payload).decode() != raw):
            raise ValueError("Invalid action review envelope")
        records = tuple(_record(entry) for entry in payload["entries"])
        if payload["schema"] != _schema(records):
            raise ValueError("Action review envelope version mismatch")
        candidate = copy(session)
        candidate.action_reviews = records
        validate_action_reviews(candidate)
        return records
    except (ValueError, TypeError, AttributeError, KeyError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_STORED_ACTION_REVIEWS") from exc


def action_reviews_view(session: DeliberationSession) -> dict:
    validate_action_reviews(session)
    return {"provenance": "RETAINED_COUNCIL_DECISION", "authority_effect": "None",
            "entries": [record.to_payload() for record in session.action_reviews]}
