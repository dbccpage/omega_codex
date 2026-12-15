"""Retained child appeal custody, without source reauthentication or live lookup. AuthorityEffect: None."""

from __future__ import annotations

import json

from omega_engine_governance.domain.council_deliberation.council_appeal import (
    MAX_APPEAL_BYTES,
    MAX_APPEAL_DEPTH,
    SCHEMA,
    CouncilAppealCommand,
    CouncilAppealLink,
)
from omega_engine_governance.domain.council_deliberation.decision import canonical_bytes
from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.council_deliberation.appeal_source_codec import (
    decode_appeal_source,
)

_LINK_FIELDS = {"schema", "command", "command_digest", "source", "source_snapshot_digest",
                "child_context_digest", "link_digest", "evidence_text", "authority_effect"}


def _digest(value: str) -> Digest:
    if type(value) is not str or len(value) != 64 or any(char not in "0123456789abcdef" for char in value):
        raise ValueError("Invalid appeal digest")
    return Digest.sha256(value)


def _unique_object(pairs: list[tuple[str, object]]) -> dict:
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate appeal key")
        result[key] = value
    return result


def _reject_constant(value: str) -> None:
    raise ValueError("Nonfinite appeal value")


def decode_appeal_link(payload: dict, depth: int = 0) -> CouncilAppealLink:
    if (depth >= MAX_APPEAL_DEPTH or type(payload) is not dict or set(payload) != _LINK_FIELDS
            or payload["schema"] != SCHEMA or payload["authority_effect"] != "None"):
        raise ValueError("Invalid appeal envelope")
    command = CouncilAppealCommand.from_payload(payload["command"])
    source = decode_appeal_source(payload["source"], depth=depth)
    result = CouncilAppealLink(command, source, _digest(payload["child_context_digest"]),
        _digest(payload["command_digest"]), _digest(payload["link_digest"]))
    if canonical_bytes(result.to_payload()) != canonical_bytes(payload):
        raise ValueError("Noncanonical appeal payload")
    return result


def encode_appeal(session: DeliberationSession) -> str | None:
    session.validate_appeal()
    if session.appeal_link is None:
        return None
    raw = canonical_bytes(session.appeal_link.to_payload())
    if len(raw) > MAX_APPEAL_BYTES:
        raise DomainInvariantError("APPEAL_EVIDENCE_TOO_LARGE")
    return raw.decode()


def decode_appeal(raw: str | None, session: DeliberationSession) -> CouncilAppealLink | None:
    if raw is None:
        return None
    try:
        if type(raw) is not str or len(raw.encode("utf-8")) > MAX_APPEAL_BYTES:
            raise ValueError("Invalid appeal JSON size")
        payload = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        link = decode_appeal_link(payload)
        if canonical_bytes(link.to_payload()).decode() != raw:
            raise ValueError("Noncanonical appeal JSON")
        link.validate_for(session.id.value, session.decision, session.topic, session.motion_text)
        return link
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_STORED_APPEAL") from exc


def appeal_view(session: DeliberationSession) -> dict | None:
    session.validate_appeal()
    return session.appeal_link.to_payload() if session.appeal_link is not None else None
