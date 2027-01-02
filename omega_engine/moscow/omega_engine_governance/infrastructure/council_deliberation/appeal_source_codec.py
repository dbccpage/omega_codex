"""Decode retained appeal sources using the existing typed ledger codecs. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_governance.domain.council_deliberation.appeal_source import (
    MAX_APPEAL_SOURCE_BYTES,
    MAX_APPEAL_SOURCE_DEPTH,
    SCHEMA,
    AppealSourceSnapshot,
)
from omega_engine_governance.domain.council_deliberation.attendance_report import GUEST_VOCABULARY
from omega_engine_governance.domain.council_deliberation.decision import canonical_bytes
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.infrastructure.council_deliberation.attendance_codec import (
    decode_attendance,
)
from omega_engine_governance.infrastructure.council_deliberation.decision_codec import (
    decode_decision,
)
from omega_engine_governance.infrastructure.council_deliberation.finalization_codec import (
    decode_finalization,
)
from omega_engine_governance.infrastructure.council_deliberation.fixture_observation_codec import (
    decode_fixture_observations,
)
from omega_engine_governance.infrastructure.council_deliberation.statement_codec import (
    decode_statements,
)

_FIELDS = {
    "schema", "session_id", "storage_revision", "topic", "decision", "motion_text", "status",
    "finalization_request", "receipt_digest", "statements", "observations", "attendance",
    "fixture_observations", "original_evidence", "prior_appeal", "authority_effect",
}


def _require_envelope(payload: dict, depth: int) -> None:
    if (type(depth) is not int or not 0 <= depth < MAX_APPEAL_SOURCE_DEPTH
            or type(payload) is not dict or set(payload) != _FIELDS
            or payload["schema"] != SCHEMA or payload["authority_effect"] != "None"):
        raise ValueError("Invalid appeal source envelope")
    if len(canonical_bytes(payload)) > MAX_APPEAL_SOURCE_BYTES:
        raise ValueError("Oversized appeal source")


def _receipt_digest(value: str) -> Digest:
    if type(value) is not str or len(value) != 64 or any(c not in "0123456789abcdef" for c in value):
        raise ValueError("Invalid appeal source receipt")
    return Digest.sha256(value)


def _session(payload: dict) -> DeliberationSession:
    council_id = payload["decision"]["context"]["council_id"]
    decision = decode_decision(canonical_bytes(payload["decision"]).decode(), payload["session_id"], council_id)
    if decision is None:
        raise ValueError("Appeal source decision required")
    return DeliberationSession(
        id=Identifier(payload["session_id"]), council_name=council_id,
        storage_revision=payload["storage_revision"], topic=payload["topic"], decision=decision,
        motion_text=payload["motion_text"], status=SessionStatus(payload["status"]),
    )


def _ledgers(payload: dict, session: DeliberationSession) -> tuple:
    binding = {"session_id": session.id.value, "context_digest": session.decision.context.digest.value}
    statements = decode_statements(canonical_bytes({"schema": "oegov-council-statements-v1", **binding,
        "entries": payload["statements"]["entries"]}).decode(), session)
    attendance = decode_attendance(canonical_bytes({"schema": "oegov-attendance-v1", **binding,
        "guest_vocabulary": GUEST_VOCABULARY, "entries": payload["attendance"]["entries"]}).decode(),
        session.id.value, session.decision.context)
    fixtures = decode_fixture_observations(canonical_bytes({"schema": "oegov-fixture-observations-v1", **binding,
        "entries": payload["fixture_observations"]}).decode(), session.id.value, session.decision.context.digest)
    return statements, attendance, fixtures


def decode_appeal_source(payload: dict, depth: int = 0) -> AppealSourceSnapshot:
    try:
        _require_envelope(payload, depth)
        session = _session(payload)
        statements, attendance, fixtures = _ledgers(payload, session)
        prior = None
        if payload["prior_appeal"] is not None:
            from omega_engine_governance.infrastructure.council_deliberation.appeal_codec import (
                decode_appeal_link,
            )

            prior = decode_appeal_link(payload["prior_appeal"], depth=depth + 1)
        source = AppealSourceSnapshot(
            session.id.value, session.storage_revision, session.topic, session.decision, session.motion_text,
            session.status, decode_finalization(canonical_bytes(payload["finalization_request"]).decode()),
            _receipt_digest(payload["receipt_digest"]), statements, canonical_bytes(payload["observations"]).decode(),
            attendance, fixtures, prior,
        )
        if canonical_bytes(source.to_payload()) != canonical_bytes(payload):
            raise ValueError("Noncanonical appeal source")
        return source
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_STORED_APPEAL_SOURCE") from exc
