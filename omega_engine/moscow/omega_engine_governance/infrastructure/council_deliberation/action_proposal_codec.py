"""Strict retained proposal storage with no acceptance inference. AuthorityEffect: None."""

from __future__ import annotations

import json
import re
from copy import copy

from omega_engine_governance.domain.council_deliberation.action_owner_response import (
    ActionOwnerResponse,
)
from omega_engine_governance.domain.council_deliberation.action_proposal import (
    MAX_ACTION_PROPOSALS,
    ActionProposal,
    ActionProposalCommand,
    validate_action_proposals,
)
from omega_engine_governance.domain.council_deliberation.decision import canonical_bytes
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.action_owner_response_codec import (
    owner_response_view,
)

SCHEMA = "oegov-action-proposals-v1"
_COMMAND_FIELDS = {"action_id", "proposed_owner_label", "description", "due_condition", "execution_scope"}
_ENTRY_FIELDS = _COMMAND_FIELDS | {
    "sequence", "request_id", "expected_storage_revision", "source_receipt_digest", "command_digest",
}


def encode_action_proposals(session: DeliberationSession, *, target_revision: int) -> str:
    validate_action_proposals(session, target_revision=target_revision)
    return canonical_bytes({
        "schema": SCHEMA, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value if session.decision else None,
        "entries": [record.to_payload() for record in session.action_proposals],
    }).decode()


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate action proposal JSON key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite action proposal JSON value")


def _digest(value: str) -> Digest:
    if type(value) is not str or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise ValueError("Invalid action proposal digest")
    return Digest.sha256(value)


def _decode_entry(entry: dict) -> ActionProposal:
    if type(entry) is not dict or set(entry) != _ENTRY_FIELDS:
        raise ValueError("Invalid action proposal entry fields")
    return ActionProposal(entry["sequence"], entry["request_id"], entry["expected_storage_revision"],
        _digest(entry["source_receipt_digest"]),
        ActionProposalCommand(**{key: entry[key] for key in _COMMAND_FIELDS}), _digest(entry["command_digest"]))


def decode_action_proposals(raw: str | None, session: DeliberationSession) -> tuple[ActionProposal, ...]:
    if raw is None:
        return ()
    try:
        if type(raw) is not str:
            raise ValueError("Action proposal JSON text required")
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        context_digest = session.decision.context.digest.value if session.decision else None
        if (type(payload) is not dict or set(payload) != {"schema", "session_id", "context_digest", "entries"}
                or payload["schema"] != SCHEMA or payload["session_id"] != session.id.value
                or payload["context_digest"] != context_digest or type(payload["entries"]) is not list
                or len(payload["entries"]) > MAX_ACTION_PROPOSALS
                or canonical_bytes(payload).decode() != raw):
            raise ValueError("Invalid action proposal envelope")
        records = tuple(_decode_entry(entry) for entry in payload["entries"])
        candidate = copy(session)
        candidate.action_proposals = records
        validate_action_proposals(candidate)
        return records
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError, DomainInvariantError) as exc:
        raise DomainInvariantError("INVALID_STORED_ACTION_PROPOSALS") from exc


def action_proposals_view(session: DeliberationSession) -> dict:
    session.validate_action_reviews()
    responses = {record.response.action_id: record for record in session.action_owner_responses}
    attempts = {record.command.action_id: record.result for record in session.action_attempts}
    reviews = {record.command.action_id: record for record in session.action_reviews}
    return {
        "provenance": "OPERATOR_RECORDED", "owner_identity_verification": "UNVERIFIED",
        "entries": [_proposal_view(record, responses.get(record.command.action_id),
                                   attempts.get(record.command.action_id, "NOT_REQUESTED"),
                                   reviews.get(record.command.action_id))
                    for record in session.action_proposals],
    }


def _proposal_view(proposal: ActionProposal, response: ActionOwnerResponse | None, execution: str, review) -> dict:
    entry = {**proposal.to_payload(), "status": "PROPOSED", "acceptance": "NOT_RECORDED",
             "execution": execution, "authority_effect": "None"}
    if response is not None:
        entry["acceptance"] = "ACCEPTED" if response.response.response == "ACCEPT" else "DECLINED"
        entry["owner_response"] = owner_response_view(response)
    if review is not None:
        entry["review"] = {"CLOSE": "CLOSED", "DEFER": "DEFERRED", "FOLLOW_UP": "FOLLOW_UP_RAISED"}[review.command.disposition]
        entry["review_record_digest"] = review.record_digest.value
    return entry
