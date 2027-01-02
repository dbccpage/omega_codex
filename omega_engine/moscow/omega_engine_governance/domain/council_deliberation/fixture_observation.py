"""Retained fixture observations, separate from council authority. AuthorityEffect: None."""

from __future__ import annotations

import base64
import json
import math
from dataclasses import dataclass
from typing import TYPE_CHECKING, Protocol

from omega_engine_governance.domain.council_deliberation.appeal_fixture_input import (
    validate_captured_appeal,
)
from omega_engine_governance.domain.council_deliberation.attendance_report import GUEST_VOCABULARY
from omega_engine_governance.domain.council_deliberation.council_statement import (
    MAX_STATEMENTS,
    CouncilStatement,
    statement_history_payload,
    validate_council_statements,
    validate_statement_records,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    POLICY_RULES,
    CouncilDecision,
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.council_deliberation.observation_command import (
    OBSERVATION_FIELDS,
)
from omega_engine_governance.domain.council_deliberation.session_status import SessionStatus
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_operations.domain.rop.result import Refusal, Result

if TYPE_CHECKING:
    from omega_engine_governance.domain.council_deliberation.deliberation_session import (
        DeliberationSession,
    )

MAX_FIXTURE_INPUT_BYTES = 262_144
MAX_FIXTURE_EVIDENCE_BYTES = 65_536
MAX_FIXTURE_RAW_BYTES = 4_194_304
MAX_FIXTURE_OBSERVATIONS = 8
ARTIFACT_NAMES = (
    "receipt.json", "summary.json", "novella.md", "ddc.jsonl", "open_obligations.jsonl",
)
# Observations recorded before the native writer stopped copying the tape.
LEGACY_DDA_TAPE = "dda_actions.jsonl"
LEGACY_ARTIFACT_NAMES = (
    "receipt.json", "summary.json", "novella.md", LEGACY_DDA_TAPE, "ddc.jsonl",
    "open_obligations.jsonl",
)
INPUT_PROVENANCE = {
    "source": "SUPPLIED_REQUEST_CONTEXT", "dialogue": "SCRIPTED_CUES",
    "obligations": "SCRIPTED_FIXTURE", "derived_conclusions": False,
}
_INPUT_FIELDS = {
    "schema", "session_id", "storage_revision", "request_id", "command_digest", "status",
    "topic", "context", "context_digest", "motion_text", "evidence_text", "ballots",
    "observations", "attendance", "prior_fixtures", "authority_effect",
}
_INPUT_EXTENSIONS = {
    "oegov-fixture-input-v1": set(),
    "oegov-fixture-input-v2": {"statements"},
    "oegov-fixture-input-v3": {"statements", "appeal_link"},
}
_INPUT_SCHEMAS = tuple(_INPUT_EXTENSIONS)


def _digest(value: Digest) -> None:
    if type(value) is not Digest or value != Digest.sha256(value):
        raise DomainInvariantError("INVALID_FIXTURE_DIGEST")


def _text_bytes(value: str, limit: int, code: str) -> bytes:
    if type(value) is not str or len(value) > limit:
        raise DomainInvariantError(code)
    try:
        raw = value.encode("utf-8")
    except UnicodeError as exc:
        raise DomainInvariantError(code) from exc
    if len(raw) > limit:
        raise DomainInvariantError(code)
    return raw


def _unique_fields(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate fixture JSON field")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite fixture JSON value")


def _finite_float(value: str) -> float:
    number = float(value)
    if not math.isfinite(number):
        raise ValueError("Nonfinite fixture JSON value")
    return number


def fixture_json_object(raw: str, limit: int = MAX_FIXTURE_RAW_BYTES) -> dict:
    """Read retained JSON without duplicate fields or nonfinite constants."""
    _text_bytes(raw, limit, "FIXTURE_EVIDENCE_INVALID")
    try:
        result = json.loads(raw, object_pairs_hook=_unique_fields, parse_constant=_reject_constant,
                            parse_float=_finite_float)
    except (ValueError, TypeError, RecursionError) as exc:
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID") from exc
    if type(result) is not dict:
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    return result


@dataclass(frozen=True, slots=True)
class FixtureObservationCommand:
    context_digest: Digest
    expected_storage_revision: int
    request_id: str
    evidence_text: str

    def __post_init__(self) -> None:
        _digest(self.context_digest)
        revision = self.expected_storage_revision
        if type(revision) is not int or not 1 <= revision < (1 << 63):
            raise DomainInvariantError("INVALID_SESSION_REVISION")
        require_identifier(self.request_id)
        _text_bytes(self.evidence_text, MAX_FIXTURE_EVIDENCE_BYTES, "FIXTURE_INPUT_TOO_LARGE")

    def to_payload(self) -> dict:
        return {
            "context_digest": self.context_digest.value,
            "expected_storage_revision": self.expected_storage_revision,
            "request_id": self.request_id, "evidence_text": self.evidence_text,
        }

    def digest(self, session_id: str) -> Digest:
        self.__post_init__()
        require_identifier(session_id)
        return content_digest(canonical_bytes({
            "schema": "oegov-fixture-observation-command-v1", "session_id": session_id,
            **self.to_payload(),
        }))


@dataclass(frozen=True, slots=True)
class FixtureObservationInput:
    session_id: str
    command: FixtureObservationCommand
    snapshot_json: str
    input_digest: Digest

    def __post_init__(self) -> None:
        require_identifier(self.session_id)
        if type(self.command) is not FixtureObservationCommand:
            raise DomainInvariantError("INVALID_FIXTURE_COMMAND")
        self.command.__post_init__()
        _digest(self.input_digest)
        raw = _text_bytes(self.snapshot_json, MAX_FIXTURE_INPUT_BYTES, "FIXTURE_INPUT_TOO_LARGE")
        snapshot = fixture_json_object(self.snapshot_json, MAX_FIXTURE_INPUT_BYTES)
        _validate_json_depth(snapshot)
        if content_digest(raw) != self.input_digest or canonical_bytes(snapshot) != raw:
            raise DomainInvariantError("INVALID_FIXTURE_INPUT")
        _validate_input_snapshot(self, snapshot)


def _matches_fields(actual: dict, expected: dict) -> bool:
    return canonical_bytes({key: actual.get(key) for key in expected}) == canonical_bytes(expected)


def _validate_json_depth(value: object, depth: int = 0) -> None:
    if type(value) not in (dict, list):
        return
    if depth >= 32:
        raise DomainInvariantError("FIXTURE_INPUT_TOO_LARGE")
    children = value.values() if type(value) is dict else value
    for child in children:
        _validate_json_depth(child, depth + 1)


def _validate_input_snapshot(input: FixtureObservationInput, snapshot: dict) -> None:
    command = input.command
    schema = snapshot.get("schema")
    if schema not in _INPUT_SCHEMAS:
        raise DomainInvariantError("INVALID_FIXTURE_INPUT")
    fields = _INPUT_FIELDS | _INPUT_EXTENSIONS[schema]
    expected = {
        "schema": schema, "session_id": input.session_id,
        "storage_revision": command.expected_storage_revision, "request_id": command.request_id,
        "command_digest": command.digest(input.session_id).value,
        "context_digest": command.context_digest.value, "evidence_text": command.evidence_text,
        "authority_effect": "None",
    }
    if set(snapshot) != fields or not _matches_fields(snapshot, expected):
        raise DomainInvariantError("INVALID_FIXTURE_INPUT")
    context = snapshot["context"]
    if type(context) is not dict or content_digest(canonical_bytes({
        "context": context, "policy": dict(POLICY_RULES),
    })) != command.context_digest:
        raise DomainInvariantError("FIXTURE_CONTEXT_MISMATCH")
    motion = _text_bytes(snapshot["motion_text"], MAX_FIXTURE_INPUT_BYTES, "SOURCE_MOTION_UNAVAILABLE")
    if not motion or content_digest(motion).value != context.get("motion_digest"):
        raise DomainInvariantError("SOURCE_MOTION_UNAVAILABLE")
    if content_digest(command.evidence_text.encode("utf-8")).value != context.get("evidence_digest"):
        raise DomainInvariantError("FIXTURE_EVIDENCE_MISMATCH")
    if snapshot["status"] not in (SessionStatus.CONVENED.value, SessionStatus.DELIBERATING.value):
        raise DomainInvariantError("INVALID_FIXTURE_INPUT")
    if schema != "oegov-fixture-input-v1":
        _validate_input_statements(input, snapshot)
    if schema == "oegov-fixture-input-v3":
        validate_captured_appeal(snapshot)


def _validate_input_statements(input: FixtureObservationInput, snapshot: dict) -> None:
    try:
        history = snapshot["statements"]
        if type(history) is not dict or type(history.get("entries")) is not list or len(history["entries"]) > MAX_STATEMENTS:
            raise ValueError("Invalid fixture statements")
        records = tuple(CouncilStatement.from_payload(entry) for entry in history["entries"])
        if canonical_bytes(history) != canonical_bytes(statement_history_payload(records)):
            raise ValueError("Invalid fixture statement metadata")
        seats = snapshot["context"]["seats"]
        if type(seats) is not list:
            raise ValueError("Invalid fixture seats")
        validate_statement_records(records, session_id=input.session_id, context_digest=input.command.context_digest,
            seat_ids=tuple(seat["seat_id"] for seat in seats), target_revision=input.command.expected_storage_revision)
    except (ValueError, TypeError, KeyError, AttributeError) as exc:
        raise DomainInvariantError("INVALID_FIXTURE_INPUT") from exc


@dataclass(frozen=True, slots=True)
class FixtureArtifact:
    name: str
    content: bytes
    sha256: Digest

    def __post_init__(self) -> None:
        if type(self.name) is not str or self.name not in LEGACY_ARTIFACT_NAMES or type(self.content) is not bytes:
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
        if len(self.content) > MAX_FIXTURE_RAW_BYTES:
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
        _digest(self.sha256)
        if content_digest(self.content) != self.sha256:
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
        try:
            self.content.decode("utf-8")
        except UnicodeError as exc:
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID") from exc


@dataclass(frozen=True, slots=True)
class FixtureObservationResult:
    task_key: str
    receipt_id: str
    native_binary_sha256: Digest
    status: str
    disposition: str
    routing_terminal: str
    raw_result_json: str
    artifacts: tuple[FixtureArtifact, ...]

    def __post_init__(self) -> None:
        require_identifier(self.task_key)
        _digest(self.native_binary_sha256)
        if type(self.receipt_id) is not str or not self.receipt_id.startswith("sha256:"):
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
        if Digest.sha256(self.receipt_id[7:]).value != self.receipt_id[7:]:
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
        labels = (self.status, self.disposition, self.routing_terminal)
        if any(type(label) is not str for label in labels) or labels != ("BOUNDED_RESIDUAL", "HOLD", "Repair"):
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
        _validate_artifacts(self)

    def hash_payload(self) -> dict:
        return {
            "task_key": self.task_key, "receipt_id": self.receipt_id,
            "native_binary_sha256": self.native_binary_sha256.value, "status": self.status,
            "disposition": self.disposition, "routing_terminal": self.routing_terminal,
            "raw_result_sha256": content_digest(self.raw_result_json.encode("utf-8")).value,
            "artifacts": [{"name": a.name, "sha256": a.sha256.value} for a in self.artifacts],
        }

    def validate_for(self, input: FixtureObservationInput) -> None:
        self.__post_init__()
        input.__post_init__()
        artifacts = {artifact.name: artifact for artifact in self.artifacts}
        summary = fixture_json_object(artifacts["summary.json"].content.decode("utf-8"))
        receipt = fixture_json_object(artifacts["receipt.json"].content.decode("utf-8"))
        _validate_result_metadata(self, summary, receipt)
        carrier = summary.get("carrier_final")
        if type(carrier) is not dict or canonical_bytes(carrier.get("input_context")) != input.snapshot_json.encode():
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
        if not _matches_fields(carrier, {"input_context_provenance": INPUT_PROVENANCE}):
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
        _validate_receipt_files(receipt, artifacts)
        _validate_raw_result(self)


def _validate_artifacts(result: FixtureObservationResult) -> None:
    if type(result.artifacts) is not tuple or any(type(a) is not FixtureArtifact for a in result.artifacts):
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    if tuple(a.name for a in result.artifacts) not in (ARTIFACT_NAMES, LEGACY_ARTIFACT_NAMES):
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    for artifact in result.artifacts:
        artifact.__post_init__()
    raw = _text_bytes(result.raw_result_json, MAX_FIXTURE_RAW_BYTES, "FIXTURE_EVIDENCE_INVALID")
    if len(raw) + sum(len(a.content) for a in result.artifacts) > MAX_FIXTURE_RAW_BYTES:
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")


def _validate_result_metadata(result: FixtureObservationResult, summary: dict, receipt: dict) -> None:
    expected = {
        "task_key": result.task_key, "receipt_id": result.receipt_id, "status": result.status,
        "disposition": result.disposition, "authority_effect": "None", "fixture_mode": True,
        "swarm_type": "governing-councils", "motion_votes_cast": 0, "retinue_voting_abstention": True,
    }
    if not _matches_fields(summary, expected) or not _matches_fields(receipt, expected):
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    if not _matches_fields(receipt, {
        "schema": "omega.woland.governing-councils-bout.v1",
        "input_context_provenance": INPUT_PROVENANCE,
    }):
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")


def _validate_receipt_files(receipt: dict, artifacts: dict[str, FixtureArtifact]) -> None:
    bound = [("summary_sha256", "summary.json"), ("novella_sha256", "novella.md"),
             ("ddc_sha256", "ddc.jsonl")]
    if LEGACY_DDA_TAPE in artifacts:
        bound.append(("dda_actions_sha256", LEGACY_DDA_TAPE))
        if artifacts[LEGACY_DDA_TAPE].content != artifacts["ddc.jsonl"].content:
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    elif "dda_actions_sha256" in receipt:
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    for field, name in bound:
        if receipt.get(field) != artifacts[name].sha256.value:
            raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")


def _validate_raw_result(result: FixtureObservationResult) -> None:
    raw = fixture_json_object(result.raw_result_json)
    if not _matches_fields(raw, {"authority_effect": "None", "routing_terminal": result.routing_terminal}):
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    outcome = raw.get("outcome")
    if type(outcome) is not dict:
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    expected = {
        "task_key": result.task_key, "receipt_id": result.receipt_id, "status": result.status,
        "disposition": result.disposition, "authority_effect": "None",
        _check_flag_key(outcome): False, "swarm_type": "governing-councils",
    }
    if not _matches_fields(outcome, expected):
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")


#: Stored raw results keep their original bytes. Rows recorded before the
#: 2026-11-12 rename carry ``is_authorized``; newer rows carry ``is_check_passed``.
#: Either is read, never both, and neither is rewritten.
_LEGACY_CHECK_FLAG = "is_authorized"
_CHECK_FLAG = "is_check_passed"


def _check_flag_key(outcome: dict) -> str:
    legacy, current = _LEGACY_CHECK_FLAG in outcome, _CHECK_FLAG in outcome
    if legacy and current:
        raise DomainInvariantError("FIXTURE_EVIDENCE_INVALID")
    return _LEGACY_CHECK_FLAG if legacy else _CHECK_FLAG


class IFixtureObservationRunner(Protocol):
    def run(self, input: FixtureObservationInput) -> Result[FixtureObservationResult, Refusal]: ...


@dataclass(frozen=True, slots=True)
class FixtureObservationRecord:
    sequence: int
    command: FixtureObservationCommand
    command_digest: Digest
    input_json: str
    input_digest: Digest
    result: FixtureObservationResult
    record_digest: Digest

    def to_payload(self) -> dict:
        result = self.result
        return {
            "sequence": self.sequence, "command": self.command.to_payload(),
            "command_digest": self.command_digest.value, "input_json": self.input_json,
            "input_digest": self.input_digest.value,
            "result": {
                "task_key": result.task_key, "receipt_id": result.receipt_id,
                "native_binary_sha256": result.native_binary_sha256.value,
                "status": result.status, "disposition": result.disposition,
                "routing_terminal": result.routing_terminal, "raw_result_json": result.raw_result_json,
                "artifacts": [{"name": artifact.name, "sha256": artifact.sha256.value,
                               "content_b64": base64.b64encode(artifact.content).decode("ascii")}
                              for artifact in result.artifacts],
            },
            "record_digest": self.record_digest.value,
        }

    def hash_payload(self) -> dict:
        return _record_hash_payload(self.sequence, self.command, self.command_digest, self.input_digest, self.result)

    def validate_for(self, session_id: str) -> FixtureObservationInput:
        if type(self.sequence) is not int or not 1 <= self.sequence <= MAX_FIXTURE_OBSERVATIONS:
            raise DomainInvariantError("INVALID_FIXTURE_RECORD")
        if type(self.command) is not FixtureObservationCommand or type(self.result) is not FixtureObservationResult:
            raise DomainInvariantError("INVALID_FIXTURE_RECORD")
        for digest in (self.command_digest, self.input_digest, self.record_digest):
            _digest(digest)
        input = FixtureObservationInput(session_id, self.command, self.input_json, self.input_digest)
        if (self.command_digest != self.command.digest(session_id)
                or self.record_digest != content_digest(canonical_bytes(self.hash_payload()))):
            raise DomainInvariantError("INVALID_FIXTURE_RECORD")
        self.result.validate_for(input)
        return input


def _record_hash_payload(sequence, command, command_digest, input_digest, result) -> dict:
    return {
        "schema": "oegov-fixture-observation-record-v1", "sequence": sequence,
        "command": command.to_payload(), "command_digest": command_digest.value,
        "input_digest": input_digest.value, "result": result.hash_payload(),
    }


def make_fixture_record(
    input: FixtureObservationInput, result: FixtureObservationResult, sequence: int,
) -> FixtureObservationRecord:
    if type(input) is not FixtureObservationInput or type(result) is not FixtureObservationResult:
        raise DomainInvariantError("INVALID_FIXTURE_RECORD")
    command_digest = input.command.digest(input.session_id)
    payload = _record_hash_payload(sequence, input.command, command_digest, input.input_digest, result)
    record = FixtureObservationRecord(sequence, input.command, command_digest, input.snapshot_json,
                                     input.input_digest, result, content_digest(canonical_bytes(payload)))
    record.validate_for(input.session_id)
    return record


def _session_decision(session: DeliberationSession) -> CouncilDecision:
    decision = session.decision
    if type(decision) is not CouncilDecision:
        raise DomainInvariantError("DECISION_CONTEXT_REQUIRED")
    if (decision.context.council_id != session.council_name
            or any(ballot.session_id != session.id.value for ballot in decision.ballots)):
        raise DomainInvariantError("DECISION_SCOPE_MISMATCH")
    CouncilDecision(decision.context, decision.ballots)
    session.validate_motion()
    if session.motion_text is None:
        raise DomainInvariantError("SOURCE_MOTION_UNAVAILABLE")
    return decision


def _observations_snapshot(session: DeliberationSession) -> dict:
    records = {name: getattr(session, name) for name in OBSERVATION_FIELDS}
    counts = session.observation_legacy_counts
    if counts is None:
        counts = {name: len(values) for name, values in records.items()}
    return {
        "records": records, "requests": session.observation_requests,
        "entries": session.observation_entries, "legacy_counts": counts,
        "legacy_request_ids": session.observation_legacy_request_ids,
    }


def _prior_fixtures(records: tuple[FixtureObservationRecord, ...]) -> list[dict]:
    return [{
        "receipt_id": record.result.receipt_id, "input_digest": record.input_digest.value,
        "record_digest": record.record_digest.value,
        "novella": next(a.content.decode("utf-8") for a in record.result.artifacts if a.name == "novella.md"),
    } for record in records]


def build_fixture_input(session: DeliberationSession, command: FixtureObservationCommand) -> FixtureObservationInput:
    if type(command) is not FixtureObservationCommand:
        raise DomainInvariantError("INVALID_FIXTURE_COMMAND")
    command.__post_init__()
    decision = _session_decision(session)
    session.validate_appeal()
    session.validate_fixture_observations()
    session.validate_attendance()
    validate_council_statements(session)
    if command.context_digest != decision.context.digest:
        raise DomainInvariantError("FIXTURE_CONTEXT_MISMATCH")
    if command.expected_storage_revision != session.storage_revision:
        raise DomainInvariantError("SESSION_REVISION_CONFLICT")
    if len(session.fixture_observations) >= MAX_FIXTURE_OBSERVATIONS:
        raise DomainInvariantError("FIXTURE_HISTORY_FULL")
    snapshot = {
        "schema": "oegov-fixture-input-v3" if session.appeal_link is not None else "oegov-fixture-input-v2",
        "session_id": session.id.value,
        "storage_revision": session.storage_revision, "request_id": command.request_id,
        "command_digest": command.digest(session.id.value).value, "status": session.status.value,
        "topic": session.topic, "context": decision.context.to_payload(),
        "context_digest": decision.context.digest.value, "motion_text": session.motion_text,
        "evidence_text": command.evidence_text, "ballots": [b.to_payload() for b in decision.ballots],
        "observations": _observations_snapshot(session),
        "statements": statement_history_payload(session.statements),
        **({"appeal_link": session.appeal_link.to_payload()} if session.appeal_link is not None else {}),
        "attendance": {"guest_vocabulary": GUEST_VOCABULARY, "provenance": "OPERATOR_REPORTED",
                       "identity_verification": "UNVERIFIED", "entries": [r.to_payload() for r in session.attendance_reports]},
        "prior_fixtures": _prior_fixtures(session.fixture_observations), "authority_effect": "None",
    }
    try:
        raw = canonical_bytes(snapshot)
    except (ValueError, TypeError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_FIXTURE_INPUT") from exc
    return FixtureObservationInput(session.id.value, command, raw.decode(), content_digest(raw))


def validate_fixture_history(session: DeliberationSession, *, target_revision: int | None = None) -> None:
    records = session.fixture_observations
    if type(records) is not tuple or len(records) > MAX_FIXTURE_OBSERVATIONS:
        raise DomainInvariantError("INVALID_FIXTURE_HISTORY")
    if not records:
        return
    decision = _session_decision(session)
    session.validate_appeal()
    revision = session.storage_revision if target_revision is None else target_revision
    if type(revision) is not int or not 1 <= revision < (1 << 63):
        raise DomainInvariantError("INVALID_SESSION_REVISION")
    validate_council_statements(session, target_revision=revision)
    previous_revision = 0
    previous_schema = "oegov-fixture-input-v1"
    request_ids = set()
    for sequence, record in enumerate(records, 1):
        if type(record) is not FixtureObservationRecord or record.sequence != sequence:
            raise DomainInvariantError("INVALID_FIXTURE_HISTORY")
        input = record.validate_for(session.id.value)
        snapshot = fixture_json_object(input.snapshot_json, MAX_FIXTURE_INPUT_BYTES)
        if _INPUT_SCHEMAS.index(snapshot["schema"]) < _INPUT_SCHEMAS.index(previous_schema):
            raise DomainInvariantError("INVALID_FIXTURE_HISTORY")
        _validate_record_scope(session, decision, record, snapshot, previous_revision, revision, request_ids)
        previous_revision = record.command.expected_storage_revision
        previous_schema = snapshot["schema"]
        request_ids.add(record.command.request_id)


def _validate_record_scope(session, decision, record, snapshot, previous_revision, revision, request_ids) -> None:
    if (record.command.request_id in request_ids
            or not previous_revision < record.command.expected_storage_revision < revision):
        raise DomainInvariantError("INVALID_FIXTURE_HISTORY")
    if (record.command.context_digest != decision.context.digest
            or canonical_bytes(snapshot["context"]) != canonical_bytes(decision.context.to_payload())
            or snapshot["motion_text"] != session.motion_text or snapshot["topic"] != session.topic):
        raise DomainInvariantError("INVALID_FIXTURE_HISTORY")
    prior = _prior_fixtures(session.fixture_observations[:record.sequence - 1])
    if canonical_bytes(snapshot["prior_fixtures"]) != canonical_bytes(prior):
        raise DomainInvariantError("INVALID_FIXTURE_HISTORY")
    if snapshot["schema"] != "oegov-fixture-input-v1":
        captured = tuple(statement for statement in session.statements
                         if statement.statement.expected_storage_revision < snapshot["storage_revision"])
        if canonical_bytes(snapshot["statements"]) != canonical_bytes(statement_history_payload(captured)):
            raise DomainInvariantError("INVALID_FIXTURE_HISTORY")
    _validate_record_appeal(session, snapshot)


def _validate_record_appeal(session: DeliberationSession, snapshot: dict) -> None:
    if snapshot["schema"] != "oegov-fixture-input-v3":
        return
    if (session.appeal_link is None
            or canonical_bytes(snapshot["appeal_link"]) != canonical_bytes(session.appeal_link.to_payload())):
        raise DomainInvariantError("INVALID_FIXTURE_HISTORY")


def find_fixture_replay(
    session: DeliberationSession, command: FixtureObservationCommand,
) -> FixtureObservationRecord | None:
    if type(command) is not FixtureObservationCommand:
        raise DomainInvariantError("INVALID_FIXTURE_COMMAND")
    command.__post_init__()
    session.validate_fixture_observations()
    for record in session.fixture_observations:
        if record.command.request_id == command.request_id:
            if record.command != command:
                raise DomainInvariantError("FIXTURE_REQUEST_CONFLICT")
            return record
    return None
