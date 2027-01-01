"""Strict retained statement custody and scoped attribution labels. AuthorityEffect: None."""

from __future__ import annotations

import json
from copy import copy

from omega_engine_governance.domain.council_deliberation.council_statement import (
    MAX_STATEMENTS,
    CouncilStatement,
    statement_history_payload,
    validate_council_statements,
)
from omega_engine_governance.domain.council_deliberation.decision import canonical_bytes
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-council-statements-v1"


def encode_statements(session: DeliberationSession, *, target_revision: int) -> str:
    validate_council_statements(session, target_revision=target_revision)
    return canonical_bytes({
        "schema": SCHEMA, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value if session.decision else None,
        "entries": [record.to_payload() for record in session.statements],
    }).decode()


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate statement JSON key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite statement JSON value")


def decode_statements(raw: str | None, session: DeliberationSession) -> tuple[CouncilStatement, ...]:
    if raw is None:
        return ()
    try:
        if type(raw) is not str:
            raise ValueError("Statement JSON text required")
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        context_digest = session.decision.context.digest.value if session.decision else None
        if (type(payload) is not dict or set(payload) != {"schema", "session_id", "context_digest", "entries"}
                or payload["schema"] != SCHEMA or payload["session_id"] != session.id.value
                or payload["context_digest"] != context_digest or type(payload["entries"]) is not list
                or len(payload["entries"]) > MAX_STATEMENTS or canonical_bytes(payload).decode() != raw):
            raise ValueError("Invalid statement envelope")
        records = tuple(CouncilStatement.from_payload(entry) for entry in payload["entries"])
        candidate = copy(session)
        candidate.statements = records
        validate_council_statements(candidate)
        return records
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_STORED_COUNCIL_STATEMENTS") from exc


def statements_view(session: DeliberationSession) -> dict:
    validate_council_statements(session)
    return statement_history_payload(session.statements)
