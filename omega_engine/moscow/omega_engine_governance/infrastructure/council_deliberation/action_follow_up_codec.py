"""Strict child provenance for a voted follow-up. AuthorityEffect: None."""

from __future__ import annotations

import json
import re
from fractions import Fraction

from omega_engine_governance.domain.council_deliberation.action_follow_up import (
    ActionFollowUpLink,
    ActionFollowUpSpec,
)
from omega_engine_governance.domain.council_deliberation.council_jurisdiction import (
    CouncilJurisdiction,
)
from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilSeat,
    DecisionContext,
    SeatRole,
    canonical_bytes,
)
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SCHEMA = "oegov-action-follow-up-v1"
_SPEC_FIELDS = {"child_session_id", "profile_id", "profile_digest", "topic", "motion_id", "motion_revision",
                "motion_text", "evidence_digest"}
_LINK_FIELDS = {"source_session_id", "source_context_digest", "source_receipt_digest", "action_id",
                "review_request_id", "review_record_digest", "review_session_id", "review_context_digest",
                "review_receipt_digest", "child_context_digest", "follow_up", "link_digest"}


def _digest(value: str) -> Digest:
    if type(value) is not str or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise ValueError("Invalid follow-up digest")
    return Digest.sha256(value)


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate follow-up JSON key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite follow-up JSON value")


def decode_follow_up_spec(payload: dict) -> ActionFollowUpSpec:
    if type(payload) is not dict or set(payload) != _SPEC_FIELDS:
        raise ValueError("Invalid follow-up specification fields")
    return ActionFollowUpSpec(**{**payload, "profile_digest": _digest(payload["profile_digest"]),
                                "evidence_digest": _digest(payload["evidence_digest"])})


def _seat(payload: dict) -> CouncilSeat:
    if type(payload) is not dict or set(payload) != {"seat_id", "weight", "role", "recused"}:
        raise ValueError("Invalid follow-up seat")
    weight = payload["weight"]
    if (type(weight) is not list or len(weight) != 2 or any(type(value) is not int for value in weight)
            or weight[1] <= 0):
        raise ValueError("Invalid follow-up weight")
    return CouncilSeat(payload["seat_id"], Fraction(*weight), SeatRole(payload["role"]), payload["recused"])


def decode_follow_up_context(payload: dict) -> DecisionContext:
    if type(payload) is not dict or type(payload.get("seats")) is not list:
        raise ValueError("Invalid follow-up context")
    fields = dict(payload)
    fields["seats"] = tuple(_seat(seat) for seat in fields["seats"])
    for key in ("motion_digest", "evidence_digest", "contract_digest"):
        fields[key] = _digest(fields[key])
    if "jurisdiction" in fields:
        fields["jurisdiction"] = CouncilJurisdiction.from_payload(fields["jurisdiction"])
    if "appeal_binding" in fields:
        fields["appeal_binding"] = _digest(fields["appeal_binding"])
    context = DecisionContext(**fields)
    if canonical_bytes(context.to_payload()) != canonical_bytes(payload):
        raise ValueError("Noncanonical follow-up context")
    return context


def encode_action_follow_up(session: DeliberationSession) -> str | None:
    session.validate_action_follow_up()
    if session.action_follow_up_link is None:
        return None
    return canonical_bytes({"schema": SCHEMA, "session_id": session.id.value,
        "context_digest": session.decision.context.digest.value,
        "link": session.action_follow_up_link.to_payload()}).decode()


def decode_action_follow_up(raw: str | None, session: DeliberationSession) -> ActionFollowUpLink | None:
    if raw is None:
        return None
    try:
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        if (type(raw) is not str or type(payload) is not dict
                or set(payload) != {"schema", "session_id", "context_digest", "link"}
                or payload["schema"] != SCHEMA or payload["session_id"] != session.id.value
                or session.decision is None or payload["context_digest"] != session.decision.context.digest.value
                or canonical_bytes(payload).decode() != raw):
            raise ValueError("Invalid follow-up envelope")
        fields = payload["link"]
        if type(fields) is not dict or set(fields) != _LINK_FIELDS:
            raise ValueError("Invalid follow-up link fields")
        fields = dict(fields)
        for key in _LINK_FIELDS:
            if key.endswith("_digest"):
                fields[key] = _digest(fields[key])
        fields["follow_up"] = decode_follow_up_spec(fields["follow_up"])
        link = ActionFollowUpLink(**fields)
        link.validate_for(session.id.value, session.decision.context, session.topic, session.motion_text)
        return link
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_STORED_ACTION_FOLLOW_UP") from exc


def action_follow_up_view(session: DeliberationSession) -> dict | None:
    session.validate_action_follow_up()
    return session.action_follow_up_link.to_payload() if session.action_follow_up_link is not None else None
