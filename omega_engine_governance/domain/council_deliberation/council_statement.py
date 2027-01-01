"""Purpose-scoped attributed statements, without votes or effects. AuthorityEffect: None."""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import TYPE_CHECKING, ClassVar

from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    canonical_bytes,
    content_digest,
    require_identifier,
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

SCHEMA = "oegov-council-statement-v1"
MAX_STATEMENTS = 256
_FIELDS = {"schema", "session_id", "context_digest", "principal_id", "seat_id", "grant_id",
           "expected_storage_revision", "request_id", "kind", "text", "evidence_digest",
           "reply_to_request_id", "signature"}


def _wire_digest(value: str) -> Digest:
    if type(value) is not str or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
    return Digest.sha256(value)


def _require_digest(value: Digest) -> None:
    if type(value) is not Digest:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
    _wire_digest(value.value)


def _require_revision(value: int) -> None:
    if type(value) is not int or not 1 <= value <= (1 << 63) - 1:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")


def _require_content(kind: str, text: str, evidence: Digest | None, reply: str | None) -> None:
    if type(kind) is not str or kind not in ("EVIDENCE", "QUESTION", "OPPOSITION", "REPLY"):
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
    if type(text) is not str or not text.strip() or len(text.encode("utf-8")) > 8192:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
    if evidence is not None:
        _require_digest(evidence)
    if kind == "EVIDENCE" and evidence is None:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
    if kind == "REPLY":
        require_identifier(reply)
    elif reply is not None:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")


@dataclass(frozen=True, slots=True)
class SignedCouncilStatement:
    session_id: str
    context_digest: Digest
    principal_id: str
    seat_id: str
    grant_id: str
    expected_storage_revision: int
    request_id: str
    kind: str
    text: str
    evidence_digest: Digest | None
    reply_to_request_id: str | None
    signature: str
    schema: ClassVar[str] = SCHEMA

    def __post_init__(self) -> None:
        try:
            for value in (self.session_id, self.principal_id, self.seat_id, self.grant_id, self.request_id):
                require_identifier(value)
            _require_digest(self.context_digest)
            _require_revision(self.expected_storage_revision)
            _wire_digest(self.signature)
            _require_content(self.kind, self.text, self.evidence_digest, self.reply_to_request_id)
        except (ValueError, TypeError, AttributeError) as exc:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT") from exc

    def signing_payload(self) -> dict:
        return {"schema": SCHEMA, "session_id": self.session_id, "context_digest": self.context_digest.value,
                "principal_id": self.principal_id, "seat_id": self.seat_id, "grant_id": self.grant_id,
                "expected_storage_revision": self.expected_storage_revision, "request_id": self.request_id,
                "kind": self.kind, "text": self.text,
                "evidence_digest": self.evidence_digest.value if self.evidence_digest is not None else None,
                "reply_to_request_id": self.reply_to_request_id}

    def to_payload(self) -> dict:
        return {**self.signing_payload(), "signature": self.signature}

    @classmethod
    def from_payload(cls, payload: dict) -> SignedCouncilStatement:
        if type(payload) is not dict or set(payload) != _FIELDS or payload["schema"] != SCHEMA:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
        values = {key: value for key, value in payload.items() if key != "schema"}
        values["context_digest"] = _wire_digest(values["context_digest"])
        if values["evidence_digest"] is not None:
            values["evidence_digest"] = _wire_digest(values["evidence_digest"])
        return cls(**values)

    @property
    def digest(self) -> Digest:
        self.__post_init__()
        return content_digest(canonical_bytes(self.to_payload()))


@dataclass(frozen=True, slots=True)
class CouncilStatement:
    sequence: int
    statement: SignedCouncilStatement
    statement_digest: Digest

    def __post_init__(self) -> None:
        if type(self.sequence) is not int or not 1 <= self.sequence <= MAX_STATEMENTS:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
        if type(self.statement) is not SignedCouncilStatement:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
        _require_digest(self.statement_digest)
        if self.statement_digest != self.statement.digest:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")

    def to_payload(self) -> dict:
        return {"sequence": self.sequence, "statement": self.statement.to_payload(),
                "statement_digest": self.statement_digest.value}

    @classmethod
    def from_payload(cls, payload: dict) -> CouncilStatement:
        if type(payload) is not dict or set(payload) != {"sequence", "statement", "statement_digest"}:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
        return cls(payload["sequence"], SignedCouncilStatement.from_payload(payload["statement"]),
                   _wire_digest(payload["statement_digest"]))


def statement_history_payload(records: tuple[CouncilStatement, ...]) -> dict:
    return {"provenance": "CONFIGURED_CREDENTIAL_AT_ADMISSION", "legal_identity_verification": "UNVERIFIED",
            "current_grant_validity": "NOT_RECHECKED", "authority_effect": "None",
            "entries": [record.to_payload() for record in records]}


def _require_scope(session: DeliberationSession, statement: SignedCouncilStatement) -> None:
    if statement.session_id != session.id.value:
        raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
    if type(session.decision) is not CouncilDecision:
        raise DomainInvariantError("DECISION_CONTEXT_REQUIRED")
    context = session.decision.context
    if session.council_name != context.council_id:
        raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
    if statement.context_digest != context.digest:
        raise DomainInvariantError("STATEMENT_CONTEXT_MISMATCH")
    if not any(seat.seat_id == statement.seat_id for seat in context.seats):
        raise DomainInvariantError("STATEMENT_SEAT_NOT_FOUND")


def _require_reply(statement: SignedCouncilStatement, previous_requests: set[str]) -> None:
    if statement.kind == "REPLY" and statement.reply_to_request_id not in previous_requests:
        raise DomainInvariantError("STATEMENT_REPLY_NOT_FOUND")


def _validate_record(record: CouncilStatement, sequence: int,
                     previous_revision: int, target_revision: int) -> None:
    if type(record) is not CouncilStatement:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
    record.__post_init__()
    if (record.sequence != sequence
            or not previous_revision < record.statement.expected_storage_revision < target_revision):
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")


def validate_statement_records(
    records: tuple[CouncilStatement, ...], *, session_id: str, context_digest: Digest,
    seat_ids: tuple[str, ...], target_revision: int,
) -> None:
    """Validate scoped historical records without reauthenticating admission credentials."""
    try:
        if type(records) is not tuple or len(records) > MAX_STATEMENTS:
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
        require_identifier(session_id)
        _require_digest(context_digest)
        _require_revision(target_revision)
        if type(seat_ids) is not tuple or not seat_ids or len(set(seat_ids)) != len(seat_ids):
            raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
        for seat_id in seat_ids:
            require_identifier(seat_id)
        requests: set[str] = set()
        previous_revision = 0
        for sequence, record in enumerate(records, 1):
            _validate_record(record, sequence, previous_revision, target_revision)
            statement = record.statement
            if (statement.session_id != session_id or statement.context_digest != context_digest
                    or statement.seat_id not in seat_ids or statement.request_id in requests):
                raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
            _require_reply(statement, requests)
            requests.add(statement.request_id)
            previous_revision = statement.expected_storage_revision
    except (ValueError, TypeError, AttributeError) as exc:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY") from exc


def validate_council_statements(session: DeliberationSession, *, target_revision: int | None = None) -> None:
    """Validate historical custody without reauthenticating credentials or verifying statement truth."""
    if type(session.statements) is not tuple:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
    if not session.statements:
        return
    if type(session.decision) is not CouncilDecision or session.council_name != session.decision.context.council_id:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT_HISTORY")
    validate_statement_records(session.statements, session_id=session.id.value,
        context_digest=session.decision.context.digest, seat_ids=tuple(seat.seat_id for seat in session.decision.context.seats),
        target_revision=session.storage_revision if target_revision is None else target_revision)


def check_council_statement(session: DeliberationSession, statement: SignedCouncilStatement) -> bool:
    """Check structural admission; a separate trusted adapter authenticates fresh statements."""
    validate_council_statements(session)
    if type(statement) is not SignedCouncilStatement:
        raise DomainInvariantError("INVALID_COUNCIL_STATEMENT")
    digest = statement.digest
    existing = next((r for r in session.statements if r.statement.request_id == statement.request_id), None)
    if existing is not None:
        if existing.statement_digest != digest:
            raise DomainInvariantError("STATEMENT_REQUEST_CONFLICT")
        return False
    _require_scope(session, statement)
    if session.status not in (SessionStatus.CONVENED, SessionStatus.DELIBERATING):
        raise DomainInvariantError("SESSION_CLOSED")
    if statement.expected_storage_revision != session.storage_revision:
        raise DomainInvariantError("SESSION_REVISION_CONFLICT")
    _require_reply(statement, {record.statement.request_id for record in session.statements})
    if len(session.statements) == MAX_STATEMENTS:
        raise DomainInvariantError("STATEMENT_LIMIT")
    session.next_storage_revision()
    return True


def record_council_statement(session: DeliberationSession, statement: SignedCouncilStatement) -> bool:
    if not check_council_statement(session, statement):
        return False
    session.statements += (CouncilStatement(len(session.statements) + 1, statement, statement.digest),)
    return True
