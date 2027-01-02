"""Self-contained fixture history storage; no native dependency on read. AuthorityEffect: None."""

from __future__ import annotations

import base64
import binascii

from omega_engine_governance.domain.council_deliberation.decision import canonical_bytes
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.fixture_observation import (
    MAX_FIXTURE_INPUT_BYTES,
    MAX_FIXTURE_OBSERVATIONS,
    MAX_FIXTURE_RAW_BYTES,
    FixtureArtifact,
    FixtureObservationCommand,
    FixtureObservationRecord,
    FixtureObservationResult,
    fixture_json_object,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-fixture-observations-v1"
_MAX_STORED_BYTES = MAX_FIXTURE_OBSERVATIONS * (3 * MAX_FIXTURE_RAW_BYTES + 4 * MAX_FIXTURE_INPUT_BYTES)


def encode_fixture_observations(session: DeliberationSession) -> str:
    session.validate_fixture_observations(target_revision=session.next_storage_revision())
    return canonical_bytes({
        "schema": SCHEMA, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value if session.decision else None,
        "entries": [record.to_payload() for record in session.fixture_observations],
    }).decode()


def _fields(value: dict, expected: set[str]) -> None:
    if type(value) is not dict or set(value) != expected:
        raise ValueError("Invalid fixture fields")


def _stored_digest(value: str) -> Digest:
    if type(value) is not str or len(value) != 64 or any(c not in "0123456789abcdef" for c in value):
        raise ValueError("Invalid fixture digest")
    return Digest.sha256(value)


def _decode_artifact(value: dict) -> FixtureArtifact:
    _fields(value, {"name", "content_b64", "sha256"})
    encoded = value["content_b64"]
    if type(encoded) is not str or len(encoded) > 4 * ((MAX_FIXTURE_RAW_BYTES + 2) // 3):
        raise ValueError("Invalid fixture bytes")
    content = base64.b64decode(encoded, validate=True)
    if base64.b64encode(content).decode("ascii") != encoded:
        raise ValueError("Noncanonical fixture bytes")
    return FixtureArtifact(value["name"], content, _stored_digest(value["sha256"]))


def _decode_result(value: dict) -> FixtureObservationResult:
    _fields(value, {"task_key", "receipt_id", "native_binary_sha256", "status", "disposition",
                    "routing_terminal", "raw_result_json", "artifacts"})
    if type(value["artifacts"]) is not list or len(value["artifacts"]) != 6:
        raise ValueError("Invalid fixture artifact list")
    return FixtureObservationResult(
        value["task_key"], value["receipt_id"], _stored_digest(value["native_binary_sha256"]),
        value["status"], value["disposition"], value["routing_terminal"], value["raw_result_json"],
        tuple(_decode_artifact(artifact) for artifact in value["artifacts"]),
    )


def _decode_record(value: dict, session_id: str) -> FixtureObservationRecord:
    _fields(value, {"sequence", "command", "command_digest", "input_json", "input_digest", "result", "record_digest"})
    command = value["command"]
    _fields(command, {"context_digest", "expected_storage_revision", "request_id", "evidence_text"})
    record = FixtureObservationRecord(
        value["sequence"], FixtureObservationCommand(_stored_digest(command["context_digest"]),
            command["expected_storage_revision"], command["request_id"], command["evidence_text"]),
        _stored_digest(value["command_digest"]), value["input_json"], _stored_digest(value["input_digest"]),
        _decode_result(value["result"]), _stored_digest(value["record_digest"]),
    )
    record.validate_for(session_id)
    return record


def decode_fixture_observations(
    raw: str | None, session_id: str, context_digest: Digest | None,
) -> tuple[FixtureObservationRecord, ...]:
    if raw is None:
        return ()
    try:
        payload = fixture_json_object(raw, _MAX_STORED_BYTES)
        _fields(payload, {"schema", "session_id", "context_digest", "entries"})
        if (payload["schema"] != SCHEMA or payload["session_id"] != session_id
                or payload["context_digest"] != (context_digest.value if context_digest else None)
                or type(payload["entries"]) is not list or len(payload["entries"]) > MAX_FIXTURE_OBSERVATIONS):
            raise ValueError("Invalid fixture envelope")
        return tuple(_decode_record(record, session_id) for record in payload["entries"])
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError, binascii.Error) as exc:
        raise DomainInvariantError("INVALID_STORED_FIXTURE_OBSERVATIONS") from exc


def fixture_observations_view(session: DeliberationSession) -> list[dict]:
    session.validate_fixture_observations()
    return [record.to_payload() for record in session.fixture_observations]
