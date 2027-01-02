"""Host evaluation of one LLM turn candidate and its run root.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from typing import Any, Mapping, Sequence

from omega_engine_pfp.domain.aggregates.artifact_bytes import canonical_json_artifact_bytes
from omega_engine_pfp.domain.entities.candidate_artifact import CandidateArtifactV1
from omega_engine_pfp.domain.entities.packet_envelope import PacketEnvelopeV2
from omega_engine_pfp.domain.ports.aggregate_rules_port import decide as decide_natively
from omega_engine_pfp.domain.shared_kernel.canonical import (
    CanonicalizationError,
    domain_digest,
    thaw,
)
from omega_engine_pfp.domain.validation import (
    _fail,
    _require_exact_dict,
    _require_positive_int,
    _require_stable_id,
    _require_string,
)
from omega_engine_pfp.domain.value_objects import LlmTurnPayloadV1

from .llm_turn_aggregate import (
    CONSEQUENTIAL_TURN_KINDS,
    DEFAULT_REQUIRED_REPLY_FIELDS,
    LLM_TURN_ENVELOPE_CONSTRAINTS,
    LLM_TURN_EVIDENCE_CEILING,
    LLM_TURN_FAMILY,
    LLM_TURN_ORACLE_POLICY,
    LLM_TURN_PACKET_FAMILY,
    LLM_TURN_TERMINAL_TARGET,
    MAX_CONTENT_BYTES,
    PAYLOAD_DOMAIN,
    POSITIVE_LLM_TERMINALS,
    REFUSAL_ATTEMPT_ID_MISBIND,
    REFUSAL_CANDIDATE_CONTENT_MISBIND,
    REFUSAL_CONTENT_DIGEST_MISMATCH,
    REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY,
    REFUSAL_TERMINAL_NOT_DERIVED,
    REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN,
    LlmTurnAttemptV1,
    LlmTurnContentArtifactV1,
    LlmTurnRunRootV1,
)


def _duplicate_rejecting_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            _fail(f"duplicate JSON key: {key}")
        result[key] = value
    return result


def loads_strict_json(text: str, label: str = "JSON") -> Any:
    """Parse JSON while refusing duplicate keys and non-finite constants."""

    def _reject_constant(value: str) -> None:
        _fail(f"non-finite JSON number is refused: {value}")

    try:
        return json.loads(
            text,
            object_pairs_hook=_duplicate_rejecting_object,
            parse_constant=_reject_constant,
        )
    except CanonicalizationError:
        raise
    except (json.JSONDecodeError, TypeError, ValueError) as exc:
        raise CanonicalizationError(f"invalid JSON in {label}") from exc


def parse_machine_reply_block(text: str) -> dict[str, str]:
    """Parse the leading machine field block of an assistant reply, natively.

    The fields keep their reply order under ``__order__``; a repeated field is
    refused with ``CanonicalizationError``.
    """
    if type(text) is not str:
        raise TypeError("text must be a string")
    answer = decide_natively("llm_turn_reply_block_parse", {"reply_text": text})
    if "error" in answer:
        _fail(str(answer["error"]))
    return {str(key): str(value) for key, value in answer["fields"].items()}


def bind_content_bytes(
    *,
    packet_id: str,
    producer_id: str,
    content_bytes: bytes,
    claimed_summary: str | None = None,
    content_encoding: str = "utf8-lf-v1",
) -> LlmTurnContentArtifactV1:
    """Content-address immutable turn body bytes into a typed content artifact."""
    if type(content_bytes) is not bytes:
        raise TypeError("content_bytes must be exact bytes")
    if len(content_bytes) > MAX_CONTENT_BYTES:
        _fail("content_bytes exceeds the content resource limit")
    digest = hashlib.sha256(content_bytes).hexdigest()
    return LlmTurnContentArtifactV1(
        packet_id=packet_id,
        producer_id=producer_id,
        content_encoding=content_encoding,
        content_sha256=digest,
        content_byte_count=len(content_bytes),
        claimed_summary=claimed_summary,
    )


def verify_content_bytes(
    artifact: LlmTurnContentArtifactV1, content_bytes: bytes
) -> None:
    """Fail closed if supplied bytes do not match the content artifact binding."""
    if type(content_bytes) is not bytes:
        raise TypeError("content_bytes must be exact bytes")
    digest = hashlib.sha256(content_bytes).hexdigest()
    if (
        digest != artifact.content_sha256
        or len(content_bytes) != artifact.content_byte_count
    ):
        _fail(REFUSAL_CONTENT_DIGEST_MISMATCH)


def build_llm_turn_envelope(
    payload: LlmTurnPayloadV1,
    *,
    task_id: str,
    carrier_id: str = "omega-llm-turn-v1",
    step_budget: int | None = None,
) -> PacketEnvelopeV2:
    """Bind a typed llm-turn payload into the host-owned packet envelope."""
    if not isinstance(payload, LlmTurnPayloadV1):
        raise TypeError("payload must be a LlmTurnPayloadV1")
    _require_string(task_id, "task_id", nonempty=True)
    _require_string(carrier_id, "carrier_id", nonempty=True)
    budget = (
        int(payload.operation_budget)
        if step_budget is None
        else _require_positive_int(step_budget, "step_budget")
    )
    manifest = payload.turn_manifest_root
    return PacketEnvelopeV2(
        task_id=task_id,
        packet_family=LLM_TURN_PACKET_FAMILY,
        carrier_id=carrier_id,
        initial_state_hash=manifest,
        payload=payload.to_dict(),
        constraints=LLM_TURN_ENVELOPE_CONSTRAINTS,
        protected_boundaries=(
            "authority_effect",
            "promotion",
            "verified",
            "trusted",
        ),
        terminal_target=LLM_TURN_TERMINAL_TARGET,
        evidence_ceiling=LLM_TURN_EVIDENCE_CEILING,
        oracle_policy=LLM_TURN_ORACLE_POLICY,
        allowed_transforms=("emit_evidence", "evaluate"),
        step_budget=budget,
        framing_mode="strict",
        packet_kind="problem",
        parent_event_id=str(payload.parent_packet_id) if payload.parent_packet_id else None,
        source_digest=manifest,
        authority_effect="None",
    )


def parse_llm_turn_envelope(
    value: PacketEnvelopeV2 | Mapping[str, Any],
) -> LlmTurnPayloadV1:
    """Strictly parse and cross-check an llm-turn envelope and payload."""
    if isinstance(value, PacketEnvelopeV2):
        envelope = PacketEnvelopeV2.from_dict(value.to_dict())
    else:
        envelope = PacketEnvelopeV2.from_dict(
            _require_exact_dict(value, "llm-turn packet envelope")
        )
    if envelope.packet_family != LLM_TURN_PACKET_FAMILY:
        _fail("llm-turn packet family is unsupported")
    if envelope.constraints != LLM_TURN_ENVELOPE_CONSTRAINTS:
        _fail("llm-turn packet constraints are not canonical")
    if envelope.terminal_target != LLM_TURN_TERMINAL_TARGET:
        _fail("llm-turn packet terminal target is unsupported")
    if envelope.evidence_ceiling != LLM_TURN_EVIDENCE_CEILING:
        _fail("llm-turn packet evidence ceiling is unsupported")
    if envelope.oracle_policy != LLM_TURN_ORACLE_POLICY:
        _fail("llm-turn packet oracle policy is unsupported")
    if (
        envelope.packet_kind != "problem"
        or envelope.framing_mode != "strict"
        or envelope.authority_effect != "None"
    ):
        _fail("llm-turn packet framing or authority is unsupported")
    primitive_payload = thaw(envelope.payload)
    payload = LlmTurnPayloadV1.from_dict(
        _require_exact_dict(primitive_payload, "llm-turn payload")
    )
    payload_parent = str(payload.parent_packet_id) if payload.parent_packet_id else None
    if envelope.parent_event_id != payload_parent:
        _fail("envelope parent_event_id does not match payload parent_packet_id")
    payload_manifest = str(payload.turn_manifest_root) if payload.turn_manifest_root else None
    if envelope.initial_state_hash != payload_manifest:
        _fail("envelope initial_state_hash does not bind the turn manifest")
    if envelope.source_digest != payload_manifest:
        _fail("envelope source_digest does not bind the turn manifest")
    return payload


def attach_llm_turn_candidate(
    envelope: PacketEnvelopeV2 | Mapping[str, Any],
    content: LlmTurnContentArtifactV1,
    *,
    producer_id: str | None = None,
    claimed_terminal: str | None = None,
    claimed_valid: bool | None = None,
    reply_text: str | None = None,
) -> CandidateArtifactV1:
    """Attach immutable turn content as an untrusted candidate for one packet."""
    payload = parse_llm_turn_envelope(envelope)
    if str(payload.turn_kind) in CONSEQUENTIAL_TURN_KINDS and reply_text is None:
        _fail(
            "consequential turns require reply_text at attach to bind reply_sha256"
        )
    if isinstance(envelope, PacketEnvelopeV2):
        packet = PacketEnvelopeV2.from_dict(envelope.to_dict())
    else:
        packet = PacketEnvelopeV2.from_dict(
            _require_exact_dict(envelope, "llm-turn packet envelope")
        )
    if not isinstance(content, LlmTurnContentArtifactV1):
        raise TypeError("content must be a LlmTurnContentArtifactV1")
    if str(content.packet_id) != str(packet.packet_id):
        _fail("content packet_id does not match the task packet")
    if str(content.content_sha256) != str(payload.content_sha256):
        _fail("content content_sha256 does not match the task payload binding")
    if int(content.content_byte_count) != int(payload.content_byte_count):
        _fail("content content_byte_count does not match the task payload binding")
    producer = producer_id or content.producer_id
    _require_stable_id(producer, "producer_id")
    machine_fields: dict[str, str] = {}
    reply_sha256: str | None = None
    if reply_text is not None:
        machine_fields = parse_machine_reply_block(reply_text)
        normalized = reply_text.replace("\r\n", "\n").replace("\r", "\n")
        reply_sha256 = hashlib.sha256(normalized.encode("utf-8")).hexdigest()
    meta: dict[str, Any] = {
        "family": LLM_TURN_FAMILY,
        "content_id": content.content_id,
        "machine_fields": machine_fields,
        "turn_kind": str(payload.turn_kind),
    }
    if reply_sha256 is not None:
        meta["reply_sha256"] = reply_sha256
    return CandidateArtifactV1(
        packet_id=packet.packet_id,
        producer_id=producer,
        payload=content.to_dict(),
        witness=content.content_sha256,
        claimed_terminal=claimed_terminal,
        claimed_valid=claimed_valid,
        metadata=meta,
        authority_effect="None",
    )


def llm_turn_task_packet_sha256(payload: LlmTurnPayloadV1) -> str:
    """Canonical digest of the task packet a run root is opened for.

    `task_packet_id` identifies the *task*; this identifies its *content*. Both
    used to be `sha256(task_id)`, which recorded the same fact twice and left
    the packet's content bound to nothing. Two turns for one task id with
    different objectives, budgets, required reply fields or kill conditions
    therefore produced an identical `run_root_id`: saving one silently
    overwrote the other, and a swapped or stale payload changed evaluation
    policy without changing any id or failing any validation.

    `identity_fields` carries `task_packet_sha256`, so digesting the payload
    here is what puts the task packet inside the run root's own identity.
    """
    return domain_digest(PAYLOAD_DOMAIN, payload.to_dict())


def _derive_llm_turn_terminal(
    *,
    refusals: set[str],
    open_obstructions: set[str],
    has_candidate: bool,
    has_content: bool,
    has_attempt: bool,
    turn_kind: str,
) -> str:
    """Recompute the turn terminal from evidence only, natively."""
    answer = decide_natively(
        "llm_turn_terminal_derive",
        {
            "refusals": sorted(refusals),
            "open_obstruction_ids": sorted(open_obstructions),
            "has_candidate": has_candidate,
            "has_content": has_content,
            "has_attempt": has_attempt,
            "turn_kind": turn_kind,
        },
    )
    return str(answer["terminal_status"])


def _assert_candidate_binds_content(
    candidate: CandidateArtifactV1, content: LlmTurnContentArtifactV1
) -> None:
    """Refuse evaluating a candidate against a substituted content artifact."""
    try:
        bound = LlmTurnContentArtifactV1.from_dict(
            _require_exact_dict(thaw(candidate.payload), "candidate.payload")
        )
    except (CanonicalizationError, TypeError, ValueError) as exc:
        _fail(f"{REFUSAL_CANDIDATE_CONTENT_MISBIND}: {exc}")
    if bound.content_id != content.content_id:
        _fail(f"{REFUSAL_CANDIDATE_CONTENT_MISBIND}: content_id mismatch")
    if candidate.witness != content.content_sha256:
        _fail(f"{REFUSAL_CANDIDATE_CONTENT_MISBIND}: witness mismatch")
    meta = thaw(candidate.metadata)
    if not isinstance(meta, Mapping):
        _fail(f"{REFUSAL_CANDIDATE_CONTENT_MISBIND}: metadata missing")
    if meta.get("content_id") != content.content_id:
        _fail(f"{REFUSAL_CANDIDATE_CONTENT_MISBIND}: metadata content_id")
    if meta.get("family") != LLM_TURN_FAMILY:
        _fail(f"{REFUSAL_CANDIDATE_CONTENT_MISBIND}: family mismatch")


def _llm_turn_rules(request: Mapping[str, Any]) -> Mapping[str, Any]:
    """Decide refusals, obstructions, disposition and terminal natively."""
    return decide_natively("llm_turn_rules_evaluate", request)


def evaluate_llm_turn_candidate(
    envelope: PacketEnvelopeV2 | Mapping[str, Any],
    candidate: CandidateArtifactV1,
    content: LlmTurnContentArtifactV1,
    *,
    prior_candidate_count: int = 0,
    operation_count: int = 1,
    content_bytes: bytes | None = None,
    reply_text: str | None = None,
    machine_phase: str = "proposal",
) -> LlmTurnRunRootV1:
    """Evaluate a turn candidate against budgets and packet fences."""
    payload = parse_llm_turn_envelope(envelope)
    if isinstance(envelope, PacketEnvelopeV2):
        packet = PacketEnvelopeV2.from_dict(envelope.to_dict())
    else:
        packet = PacketEnvelopeV2.from_dict(
            _require_exact_dict(envelope, "llm-turn packet envelope")
        )
    if not isinstance(candidate, CandidateArtifactV1):
        raise TypeError("candidate must be a CandidateArtifactV1")
    if not isinstance(content, LlmTurnContentArtifactV1):
        raise TypeError("content must be a LlmTurnContentArtifactV1")
    if candidate.packet_id != packet.packet_id or content.packet_id != packet.packet_id:
        _fail("candidate/content packet_id does not match the task packet")
    CandidateArtifactV1.from_dict(candidate.to_dict())
    _assert_candidate_binds_content(candidate, content)
    _ = candidate.claimed_valid

    if content_bytes is not None:
        verify_content_bytes(content, content_bytes)
    meta_raw = thaw(candidate.metadata)
    meta: Mapping[str, Any] = meta_raw if isinstance(meta_raw, Mapping) else {}
    raw_fields = meta.get("machine_fields")
    attached_reply = meta.get("reply_sha256")
    decided = _llm_turn_rules(
        {
            "turn_kind": str(payload.turn_kind),
            "metadata_is_mapping": isinstance(meta_raw, Mapping),
            "reply_sha256_truthy": bool(attached_reply),
            "attached_reply_sha256": (
                attached_reply if isinstance(attached_reply, str) and attached_reply else None
            ),
            "machine_fields": (
                {str(key): str(value) for key, value in raw_fields.items()}
                if isinstance(raw_fields, Mapping)
                else None
            ),
            "content_bytes_hex": None if content_bytes is None else content_bytes.hex(),
            "reply_text": reply_text,
            "content_sha256": str(content.content_sha256),
            "payload_content_sha256": str(payload.content_sha256),
            "candidate_budget": int(payload.candidate_budget),
            "operation_budget": int(payload.operation_budget),
            "prior_candidate_count": prior_candidate_count,
            "operation_count": operation_count,
            "required_reply_fields": list(payload.required_reply_fields),
            "packet_id": str(packet.packet_id) if packet.packet_id else None,
            "parent_packet_id": (
                str(payload.parent_packet_id) if payload.parent_packet_id else None
            ),
            "candidate_id": str(candidate.candidate_id) if candidate.candidate_id else None,
            "machine_phase": machine_phase,
            "claimed_valid": candidate.claimed_valid,
        }
    )
    if "error" in decided:
        _fail(decided["error"])
    refusals = decided["refusals"]
    open_obstructions = decided["open_obstruction_ids"]
    attempt_disposition = decided["attempt_disposition"]
    attempt_refusals = tuple(decided["attempt_refusal_codes"])
    terminal = decided["terminal_status"]

    packet_bytes = canonical_json_artifact_bytes(packet.to_dict())
    attempt = LlmTurnAttemptV1(
        attempt_index=0,
        candidate_id=candidate.candidate_id,
        content_id=content.content_id,
        operation_count=operation_count,
        disposition=attempt_disposition,
        refusal_codes=attempt_refusals,
    )
    return LlmTurnRunRootV1(
        task_packet_id=packet.packet_id,
        task_packet_sha256=hashlib.sha256(packet_bytes).hexdigest(),
        turn_kind=str(payload.turn_kind),
        candidate_ids=(candidate.candidate_id,),
        content_ids=(content.content_id,),
        attempts=(attempt,),
        refusals=tuple(refusals),
        terminal_status=terminal,
        open_obstruction_ids=tuple(open_obstructions),
    )


def verify_llm_turn_run_root_shape(
    value: LlmTurnRunRootV1 | Mapping[str, Any],
) -> LlmTurnRunRootV1:
    """Parse + terminal re-derivation + attempt ID cross-links (not full replay)."""
    if isinstance(value, LlmTurnRunRootV1):
        root = LlmTurnRunRootV1.from_dict(value.to_dict())
    else:
        root = LlmTurnRunRootV1.from_dict(
            _require_exact_dict(value, "llm-turn run root")
        )
    if root.terminal_status == "VerifiedProposal":
        _fail(REFUSAL_VERIFIED_PROPOSAL_FORBIDDEN)
    candidate_set = set(root.candidate_ids)
    content_set = set(root.content_ids)
    for attempt in root.attempts:
        if attempt.candidate_id not in candidate_set:
            _fail(f"{REFUSAL_ATTEMPT_ID_MISBIND}: candidate_id")
        if attempt.content_id not in content_set:
            _fail(f"{REFUSAL_ATTEMPT_ID_MISBIND}: content_id")
    expected = _derive_llm_turn_terminal(
        refusals=set(root.refusals),
        open_obstructions=set(root.open_obstruction_ids),
        has_candidate=bool(root.candidate_ids),
        has_content=bool(root.content_ids),
        has_attempt=bool(root.attempts),
        turn_kind=root.turn_kind,
    )
    if expected != root.terminal_status:
        _fail(
            f"{REFUSAL_TERMINAL_NOT_DERIVED}: wire={root.terminal_status} "
            f"derived={expected}"
        )
    return root


def verify_llm_turn_run_root(
    value: LlmTurnRunRootV1 | Mapping[str, Any],
    *,
    packet: PacketEnvelopeV2 | Mapping[str, Any] | None = None,
    candidate: CandidateArtifactV1 | None = None,
    content: LlmTurnContentArtifactV1 | None = None,
    content_bytes: bytes | None = None,
    reply_text: str | None = None,
    prior_candidate_count: int = 0,
    operation_count: int = 1,
    machine_phase: str = "proposal",
) -> LlmTurnRunRootV1:
    """Shape-check plus optional full evaluate replay for positive terminals."""
    root = verify_llm_turn_run_root_shape(value)
    if root.terminal_status not in POSITIVE_LLM_TERMINALS:
        return root
    if packet is None or candidate is None or content is None or content_bytes is None:
        _fail(REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY)
    if root.turn_kind in CONSEQUENTIAL_TURN_KINDS and reply_text is None:
        _fail(REFUSAL_POSITIVE_TERMINAL_NEEDS_REPLAY)
    recomputed = evaluate_llm_turn_candidate(
        packet,
        candidate,
        content,
        prior_candidate_count=prior_candidate_count,
        operation_count=operation_count,
        content_bytes=content_bytes,
        reply_text=reply_text,
        machine_phase=machine_phase,
    )
    if recomputed.run_root_id != root.run_root_id:
        _fail(
            f"{REFUSAL_TERMINAL_NOT_DERIVED}: run_root_id replay mismatch "
            f"wire={root.run_root_id} derived={recomputed.run_root_id}"
        )
    return root


def build_payload_from_content(
    *,
    objective: str,
    role: str,
    turn_kind: str,
    content_bytes: bytes,
    candidate_budget: int = 3,
    operation_budget: int = 20,
    parent_packet_id: str | None = None,
    conversation_root_id: str | None = None,
    required_reply_fields: Sequence[str] | None = None,
) -> LlmTurnPayloadV1:
    """Convenience constructor that binds content bytes into a payload."""
    if type(content_bytes) is not bytes:
        raise TypeError("content_bytes must be exact bytes")
    if len(content_bytes) > MAX_CONTENT_BYTES:
        _fail("content_bytes exceeds the content resource limit")
    fields = (
        DEFAULT_REQUIRED_REPLY_FIELDS
        if required_reply_fields is None
        else tuple(required_reply_fields)
    )
    return LlmTurnPayloadV1(
        objective=objective,
        role=role,
        turn_kind=turn_kind,
        content_sha256=hashlib.sha256(content_bytes).hexdigest(),
        content_byte_count=len(content_bytes),
        candidate_budget=candidate_budget,
        operation_budget=operation_budget,
        required_reply_fields=tuple(sorted(set(fields))),
        parent_packet_id=parent_packet_id,
        conversation_root_id=conversation_root_id,
    )


