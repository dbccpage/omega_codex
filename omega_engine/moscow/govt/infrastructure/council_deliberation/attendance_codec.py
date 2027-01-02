"""Strict storage of operator reports, without identity attestation. AuthorityEffect: None."""

from __future__ import annotations

import json

from omega_engine_governance.domain.council_deliberation.attendance_report import (
    GUEST_VOCABULARY,
    INVITED_GUESTS,
    AttendanceCommand,
    AttendanceReport,
    validate_attendance_history,
)
from omega_engine_governance.domain.council_deliberation.decision import DecisionContext
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-attendance-v1"


def encode_attendance(session: DeliberationSession) -> str:
    session.validate_attendance()
    return json.dumps({
        "schema": SCHEMA, "guest_vocabulary": GUEST_VOCABULARY, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value if session.decision else None,
        "entries": [report.to_payload() for report in session.attendance_reports],
    }, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate attendance JSON key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite attendance JSON value")


def _decode_entry(entry: dict) -> AttendanceReport:
    command_fields = {"target_type", "target_id", "presence", "previous_report_sequence", "note"}
    if type(entry) is not dict or set(entry) != command_fields | {"sequence", "request_id", "command_digest"}:
        raise ValueError("Invalid attendance entry fields")
    digest = entry["command_digest"]
    if type(digest) is not str or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
        raise ValueError("Invalid attendance command digest")
    command = AttendanceCommand(**{key: entry[key] for key in command_fields})
    return AttendanceReport(entry["sequence"], entry["request_id"], command, Digest.sha256(digest))


def _decode_payload(payload: dict, session_id: str, context: DecisionContext | None) -> tuple[AttendanceReport, ...]:
    keys = {"schema", "guest_vocabulary", "session_id", "context_digest", "entries"}
    if type(payload) is not dict or set(payload) != keys:
        raise ValueError("Invalid attendance envelope")
    if context is not None and type(context) is not DecisionContext:
        raise ValueError("Invalid attendance context")
    if (payload["schema"] != SCHEMA or payload["guest_vocabulary"] != GUEST_VOCABULARY
            or payload["session_id"] != session_id
            or payload["context_digest"] != (context.digest.value if context else None)
            or type(payload["entries"]) is not list):
        raise ValueError("Attendance envelope binding mismatch")
    reports = tuple(_decode_entry(entry) for entry in payload["entries"])
    validate_attendance_history(reports, session_id, context)
    return reports


def decode_attendance(
    raw: str | None, session_id: str, context: DecisionContext | None,
) -> tuple[AttendanceReport, ...]:
    if raw is None:
        return ()
    try:
        if type(raw) is not str:
            raise ValueError("Attendance JSON text required")
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        return _decode_payload(payload, session_id, context)
    except (ValueError, TypeError, KeyError, RecursionError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_STORED_ATTENDANCE") from exc


def attendance_view(session: DeliberationSession) -> dict:
    latest = session.validate_attendance()
    seats = session.decision.context.seats if session.decision else ()
    targets = [("SEAT", seat.seat_id) for seat in seats]
    targets.extend(("INVITED_GUEST", guest) for guest in INVITED_GUESTS)
    current = []
    for target_type, target_id in targets:
        report = latest.get((target_type, target_id))
        current.append({
            "target_type": target_type, "target_id": target_id,
            "presence": report.command.presence if report else "UNKNOWN",
            "report_sequence": report.sequence if report else None,
            "note": report.command.note if report else None,
        })
    return {
        "provenance": "OPERATOR_REPORTED", "identity_verification": "UNVERIFIED",
        "entries": [report.to_payload() for report in session.attendance_reports], "current": current,
    }
