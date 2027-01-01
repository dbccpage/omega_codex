"""Strict versioned identities for approval, rejection and no-quorum closure. AuthorityEffect: None."""

import json

from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.council_deliberation.finalization_request import (
    FinalizationRequest,
    NoQuorumFinalizationRequest,
    RejectionFinalizationRequest,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-finalization-request-v1"
REJECTION_SCHEMA = "oegov-finalization-request-v2"
NO_QUORUM_SCHEMA = "oegov-finalization-request-v3"


def _unique_fields(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate finalization field")
        result[key] = value
    return result


def encode_finalization(session: DeliberationSession) -> str | None:
    session.validate_finalization_request()
    record = session.finalization_request
    if record is None:
        return None
    if type(record) is NoQuorumFinalizationRequest:
        return json.dumps({
            "schema": NO_QUORUM_SCHEMA, "kind": "CLOSE_NO_QUORUM",
            "request_id": record.request_id, "command_digest": record.command_digest.value,
            "decision_receipt_digest": record.decision_receipt_digest.value,
        }, sort_keys=True)
    if type(record) is RejectionFinalizationRequest:
        return json.dumps({
            "schema": REJECTION_SCHEMA, "kind": "CLOSE_REJECTED",
            "request_id": record.request_id, "command_digest": record.command_digest.value,
            "decision_receipt_digest": record.decision_receipt_digest.value,
        }, sort_keys=True)
    return json.dumps({"schema": SCHEMA, "request_id": record.request_id,
                       "command_digest": record.command_digest.value}, sort_keys=True)


def _stored_digest(value: object) -> Digest:
    if type(value) is not str or len(value) != 64 or any(c not in "0123456789abcdef" for c in value):
        raise ValueError("Invalid finalization digest")
    return Digest.sha256(value)


def _decode_record(
    record: object,
) -> FinalizationRequest | RejectionFinalizationRequest | NoQuorumFinalizationRequest:
    if type(record) is not dict:
        raise ValueError("Invalid finalization envelope")
    base_fields = {"schema", "request_id", "command_digest"}
    if record.get("schema") == SCHEMA and set(record) == base_fields:
        return FinalizationRequest(record["request_id"], _stored_digest(record["command_digest"]))
    if (record.get("schema") == REJECTION_SCHEMA and record.get("kind") == "CLOSE_REJECTED"
            and set(record) == base_fields | {"kind", "decision_receipt_digest"}):
        return RejectionFinalizationRequest(
            record["request_id"], _stored_digest(record["command_digest"]),
            _stored_digest(record["decision_receipt_digest"]),
        )
    if (record.get("schema") == NO_QUORUM_SCHEMA and record.get("kind") == "CLOSE_NO_QUORUM"
            and set(record) == base_fields | {"kind", "decision_receipt_digest"}):
        return NoQuorumFinalizationRequest(
            record["request_id"], _stored_digest(record["command_digest"]),
            _stored_digest(record["decision_receipt_digest"]),
        )
    raise ValueError("Invalid finalization envelope")


def decode_finalization(
    raw: str | None,
) -> FinalizationRequest | RejectionFinalizationRequest | NoQuorumFinalizationRequest | None:
    if raw is None:
        return None
    try:
        if type(raw) is not str:
            raise ValueError("Expected JSON text")
        return _decode_record(json.loads(raw, object_pairs_hook=_unique_fields))
    except (ValueError, TypeError, RecursionError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_STORED_FINALIZATION_REQUEST") from exc
