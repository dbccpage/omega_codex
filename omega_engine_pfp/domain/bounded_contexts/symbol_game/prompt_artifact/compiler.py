"""Compiler, builder, and factory functions for PromptArtifact and EliminationReceipt.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Sequence

from omega_engine_pfp.domain.shared_kernel import (
    DEFAULT_REQUIRED_FIELDS,
    RegimeKind,
    ResidualColour,
)
from omega_engine_pfp.domain.validation import (
    _fail,
    _require_bool,
    normalize_utf8_lf,
    raw_content_sha256,
)
from omega_engine_pfp.domain.value_objects.wire_keys import REGIME_KINDS

from .entity import EliminationReceiptV1, PromptArtifactV1
from .value_objects import (
    DemandItemV1,
    ObjectiveTypedV1,
    ObstructionHintV1,
)


def compile_prompt_artifact(
    *,
    regime_kind: str | RegimeKind,
    regime_definition_bytes: bytes,
    prompt_body_bytes: bytes,
    objective_typed: ObjectiveTypedV1,
    admitted_constructors: Sequence[str] = (),
    open_obstructions: Sequence[ObstructionHintV1] = (),
    demand_set: Sequence[DemandItemV1] = (),
    kill_conditions: Sequence[str] = (),
    required_reply_fields: Sequence[str] = (),
    residual_colour: str | ResidualColour = ResidualColour.OPEN,
    dual_witness_required: bool | None = None,
    dual_witness_ref: str | None = None,
    parent_packet_id: str | None = None,
    conversation_root_id: str | None = None,
    normalize_body: bool = True,
) -> PromptArtifactV1:
    """Host-side compile. Sorts arrays here; verify path never silent-sorts."""
    if type(regime_definition_bytes) is not bytes:
        raise TypeError("regime_definition_bytes must be exact bytes")
    if type(prompt_body_bytes) is not bytes:
        raise TypeError("prompt_body_bytes must be exact bytes")
    _require_bool(normalize_body, "normalize_body")

    regime_kind_str = (
        regime_kind.value if isinstance(regime_kind, RegimeKind) else str(regime_kind)
    )
    residual_colour_str = (
        residual_colour.value
        if isinstance(residual_colour, ResidualColour)
        else str(residual_colour)
    )

    if regime_kind_str not in REGIME_KINDS:
        _fail("regime_kind is unsupported")

    regime_id, _ = raw_content_sha256(normalize_utf8_lf(regime_definition_bytes))

    body = normalize_utf8_lf(prompt_body_bytes) if normalize_body else prompt_body_bytes
    body_sha, body_len = raw_content_sha256(body)

    constructors = tuple(sorted(set(admitted_constructors)))
    kills = tuple(sorted(set(kill_conditions))) if kill_conditions else ("F-01_inherited_meaning",)
    reply_fields = (
        tuple(sorted(set(required_reply_fields)))
        if required_reply_fields
        else tuple(sorted(set(DEFAULT_REQUIRED_FIELDS)))
    )
    obs = tuple(sorted(open_obstructions, key=lambda o: str(o.obstruction_id)))
    demands = tuple(sorted(demand_set, key=lambda d: str(d.demand_id)))

    if dual_witness_required is None:
        dual_witness_required = (residual_colour_str == ResidualColour.EXACT.value)

    return PromptArtifactV1(
        regime_id=regime_id,
        regime_kind=regime_kind_str,
        admitted_constructors=constructors,
        open_obstructions=obs,
        demand_set=demands,
        kill_conditions=kills,
        required_reply_fields=reply_fields,
        objective_typed=objective_typed,
        residual_colour=residual_colour_str,
        dual_witness_required=dual_witness_required,
        dual_witness_ref=dual_witness_ref,
        prompt_body_sha256=body_sha,
        prompt_body_byte_count=body_len,
        parent_packet_id=parent_packet_id,
        conversation_root_id=conversation_root_id,
    )


def prompt_artifact_to_content_binding(
    artifact: PromptArtifactV1,
) -> tuple[str, int]:
    """LlmTurnPayloadV1.content_sha256 must equal prompt body, not artifact id."""
    return artifact.prompt_body_sha256, artifact.prompt_body_byte_count


prompt_artifact_to_turn_content_binding = prompt_artifact_to_content_binding


def build_payload_from_prompt_artifact(
    artifact: PromptArtifactV1,
    *,
    task_id: str = "prompt_artifact_task",
    role: str = "user",
    turn_kind: str = "prose",
    candidate_budget: int = 3,
    operation_budget: int = 20,
) -> Any:
    """Build an LlmTurnPayloadV1 bound to a PromptArtifactV1."""
    from omega_engine_pfp.domain.aggregates.llm_turn_run_root import LlmTurnPayloadV1

    content_sha, content_len = prompt_artifact_to_content_binding(artifact)
    objective_summary = str(artifact.objective_typed.summary)
    objective_text = f"[prompt_artifact:{artifact.prompt_artifact_id}] {objective_summary}"
    return LlmTurnPayloadV1.create(
        task_id=task_id,
        role=role,
        turn_kind=turn_kind,
        objective=objective_text,
        prompt_artifact_id=artifact.prompt_artifact_id,
        prompt_body_sha256=content_sha,
        prompt_body_bytes_len=content_len,
        required_reply_fields=artifact.required_reply_fields,
        candidate_budget=candidate_budget,
        operation_budget=operation_budget,
    )


def create_elimination_receipt(
    *,
    packet_id: str,
    prior_residual_colour: str | ResidualColour,
    new_residual_colour: str | ResidualColour,
    evidence_root: str,
    eliminated_obstruction_ids: Sequence[str] = (),
    dual_witness_ref: str | None = None,
) -> EliminationReceiptV1:
    """Host-authored constructor for an elimination receipt.

    Sorts eliminated_obstruction_ids and enforces residual transition law.
    """
    prior_str = (
        prior_residual_colour.value
        if isinstance(prior_residual_colour, ResidualColour)
        else str(prior_residual_colour)
    )
    new_str = (
        new_residual_colour.value
        if isinstance(new_residual_colour, ResidualColour)
        else str(new_residual_colour)
    )
    elim_tuple = tuple(sorted(set(eliminated_obstruction_ids)))

    return EliminationReceiptV1(
        packet_id=packet_id,
        eliminated_obstruction_ids=elim_tuple,
        prior_residual_colour=prior_str,
        new_residual_colour=new_str,
        evidence_root=evidence_root,
        dual_witness_ref=dual_witness_ref,
    )


__all__ = [
    "build_payload_from_prompt_artifact",
    "compile_prompt_artifact",
    "create_elimination_receipt",
    "prompt_artifact_to_content_binding",
    "prompt_artifact_to_turn_content_binding",
]
