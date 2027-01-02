"""Byte custody for captured appeal inputs; no route or signature admission. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_governance.domain.council_deliberation.decision import (
    canonical_bytes,
    content_digest,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

_FIELDS = {"schema", "command", "command_digest", "source", "source_snapshot_digest",
           "child_context_digest", "link_digest", "evidence_text", "authority_effect"}


def _hash(value: dict) -> str:
    return content_digest(canonical_bytes(value)).value


def validate_captured_appeal(snapshot: dict) -> None:
    """Verify raw capture bindings; the session owns typed source/route validation."""
    # Deferred to avoid the appeal source -> fixture record dependency cycle.
    from omega_engine_governance.domain.council_deliberation.council_appeal import (
        CouncilAppealCommand,
    )

    try:
        link = snapshot["appeal_link"]
        if (type(link) is not dict or set(link) != _FIELDS
                or link["schema"] != "oegov-council-appeal-v1" or link["authority_effect"] != "None"):
            raise ValueError("Invalid captured appeal envelope")
        command = CouncilAppealCommand.from_payload(link["command"])
        source = link["source"]
        if (type(source) is not dict or source["schema"] != "oegov-appeal-source-v1"
                or source["authority_effect"] != "None"):
            raise ValueError("Invalid captured appeal source")
        source_digest = _hash(source)
        command_digest = command.digest(source["session_id"]).value
        _validate_hashes(snapshot, link, source_digest, command_digest)
        _validate_command_scope(snapshot, command, source)
        _validate_motion_evidence(snapshot, link, command, source, source_digest)
    except (ValueError, TypeError, KeyError, AttributeError, RecursionError) as exc:
        raise DomainInvariantError("INVALID_FIXTURE_APPEAL") from exc


def _validate_hashes(snapshot, link, source_digest, command_digest) -> None:
    binding = _hash({"schema": "oegov-appeal-binding-v1", "source_snapshot_digest": source_digest,
                     "command_digest": command_digest})
    if (link["source_snapshot_digest"] != source_digest or link["command_digest"] != command_digest
            or snapshot["context"].get("appeal_binding") != binding
            or link["child_context_digest"] != snapshot["context_digest"]
            or link["link_digest"] != _hash({k: v for k, v in link.items() if k != "link_digest"})):
        raise ValueError("Captured appeal hash mismatch")


def _validate_command_scope(snapshot, command, source) -> None:
    if (type(source["storage_revision"]) is not int or type(snapshot["context"]["motion_revision"]) is not int
            or command.child_session_id != snapshot["session_id"] or command.topic != snapshot["topic"]
            or command.motion_id != snapshot["context"]["motion_id"] or snapshot["context"]["motion_revision"] != 1
            or command.expected_source_revision != source["storage_revision"]
            or command.source_context_digest.value != source["decision"]["context_digest"]
            or command.source_receipt_digest.value != source["receipt_digest"]):
        raise ValueError("Captured appeal scope mismatch")


def _validate_motion_evidence(snapshot, link, command, source, source_digest) -> None:
    evidence = canonical_bytes({"schema": "oegov-appeal-evidence-v1", "source_snapshot_digest": source_digest,
                                "new_evidence_digest": command.new_evidence_digest.value}).decode()
    motion = canonical_bytes({"schema": "oegov-appeal-motion-v1", "source_session_id": source["session_id"],
        "source_context_digest": command.source_context_digest.value,
        "source_receipt_digest": command.source_receipt_digest.value, "source_snapshot_digest": source_digest,
        "profile_id": command.profile_id, "profile_digest": command.profile_digest.value,
        "route_kind": command.route_kind, "reason": command.reason,
        "new_evidence_digest": command.new_evidence_digest.value, "authority_effect": "None"}).decode()
    if link["evidence_text"] != evidence or snapshot["evidence_text"] != evidence or snapshot["motion_text"] != motion:
        raise ValueError("Captured appeal text mismatch")
