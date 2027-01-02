"""Direct unit tests for the decomposed prompt_artifact domain package.

AuthorityEffect: None.

Tests:
1. Forwarding shim parity with canonical symbols.
2. Value objects (ObstructionHintV1, DemandItemV1, ObjectiveTypedV1) validation and wire parsing.
3. Entity roots (PromptArtifactV1, EliminationReceiptV1) validation and invariants.
4. Presenter functions (render_prompt_body, render/parse elimination receipt).
5. Compiler functions (compile_prompt_artifact, build_payload, bindings).
"""

from __future__ import annotations

import pytest

import omega_engine_pfp.domain.aggregates.prompt_artifact as legacy
import omega_engine_pfp.domain.prompt_artifact as canonical
from omega_engine_pfp.domain.prompt_artifact.compiler import (
    build_payload_from_prompt_artifact,
    compile_prompt_artifact,
    create_elimination_receipt,
    prompt_artifact_to_content_binding,
    prompt_artifact_to_turn_content_binding,
)
from omega_engine_pfp.domain.prompt_artifact.constants import (
    DEFAULT_REQUIRED_REPLY_FIELDS,
    ELIMINATION_RECEIPT_SCHEMA,
    PROMPT_ARTIFACT_SCHEMA,
)
from omega_engine_pfp.domain.prompt_artifact.presenter import (
    parse_elimination_receipt_block,
    render_elimination_receipt_block,
    render_prompt_body,
)
from omega_engine_pfp.domain.prompt_artifact.value_objects import (
    DemandItemV1,
    ObjectiveTypedV1,
    ObstructionHintV1,
)
from omega_engine_pfp.domain.shared_kernel import ResidualColour


def test_forwarding_shim_symbol_parity() -> None:
    """Verify that the legacy aggregate re-exports are identical to canonical symbols."""
    assert legacy.PromptArtifactV1 is canonical.PromptArtifactV1
    assert legacy.EliminationReceiptV1 is canonical.EliminationReceiptV1
    assert legacy.ObstructionHintV1 is canonical.ObstructionHintV1
    assert legacy.DemandItemV1 is canonical.DemandItemV1
    assert legacy.ObjectiveTypedV1 is canonical.ObjectiveTypedV1
    assert legacy.compile_prompt_artifact is canonical.compile_prompt_artifact
    assert legacy.render_prompt_body is canonical.render_prompt_body
    assert legacy.render_elimination_receipt_block is canonical.render_elimination_receipt_block
    assert legacy.parse_elimination_receipt_block is canonical.parse_elimination_receipt_block
    assert legacy.build_payload_from_prompt_artifact is canonical.build_payload_from_prompt_artifact
    assert legacy.create_elimination_receipt is canonical.create_elimination_receipt
    assert legacy.PROMPT_ARTIFACT_SCHEMA is canonical.PROMPT_ARTIFACT_SCHEMA
    assert legacy.ELIMINATION_RECEIPT_SCHEMA is canonical.ELIMINATION_RECEIPT_SCHEMA
    assert legacy.AUTHORITY_EFFECT_NONE == canonical.AUTHORITY_EFFECT_NONE == "None"


def test_obstruction_hint_value_object_roundtrip() -> None:
    """ObstructionHintV1 wire dict roundtrip and validation."""
    hint = ObstructionHintV1.create(
        obstruction_id="obs_01",
        family="syntax",
        residual_colour=ResidualColour.OPEN,
        magnitude=0.5,
    )
    wire = hint.to_dict()
    assert wire["obstruction_id"] == "obs_01"
    assert wire["family"] == "syntax"
    assert wire["residual_colour"] == "Open"
    assert wire["magnitude"] == 0.5

    restored = ObstructionHintV1.from_dict(wire)
    assert restored == hint


def test_obstruction_hint_invalid_colour_refusal() -> None:
    """ObstructionHintV1 rejects invalid residual colours."""
    with pytest.raises(ValueError):
        ObstructionHintV1.create(
            obstruction_id="obs_01",
            family="syntax",
            residual_colour="INVALID_COLOUR",
        )


def test_demand_item_value_object_roundtrip() -> None:
    """DemandItemV1 wire dict roundtrip."""
    demand = DemandItemV1.create(
        demand_id="dem_01",
        kind="repair",
        note="Ensure zero linter failures",
    )
    wire = demand.to_dict()
    assert wire["demand_id"] == "dem_01"
    assert wire["kind"] == "repair"
    assert wire["note"] == "Ensure zero linter failures"

    restored = DemandItemV1.from_dict(wire)
    assert restored == demand


def test_objective_typed_value_object() -> None:
    """ObjectiveTypedV1 enforces sorted, deduplicated targets."""
    obj = ObjectiveTypedV1.create(
        kind="prompt_turn",
        summary="Retract failed cochain",
        target_obstruction_ids=("obs_a", "obs_b"),
        target_demand_ids=("dem_1", "dem_2"),
    )
    wire = obj.to_dict()
    assert wire["kind"] == "prompt_turn"
    assert wire["summary"] == "Retract failed cochain"
    assert wire["target_obstruction_ids"] == ["obs_a", "obs_b"]
    assert wire["target_demand_ids"] == ["dem_1", "dem_2"]

    restored = ObjectiveTypedV1.from_dict(wire)
    assert restored == obj

    # Unsorted targets on wire raise ValueError
    wire_bad = dict(wire)
    wire_bad["target_obstruction_ids"] = ["obs_b", "obs_a"]
    with pytest.raises(ValueError, match="must be sorted"):
        ObjectiveTypedV1.from_dict(wire_bad)


def test_compile_prompt_artifact_and_body_render() -> None:
    """Test compiling PromptArtifactV1 and rendering its body."""
    hint = ObstructionHintV1.create(
        obstruction_id="obs_01",
        family="type_error",
        residual_colour=ResidualColour.OPEN,
    )
    demand = DemandItemV1.create(demand_id="dem_01", kind="code")
    objective = ObjectiveTypedV1.create(kind="prompt_turn", summary="Fix syntax")

    regime_bytes = b"regime specification v1"
    prompt_body = render_prompt_body(
        regime_bytes,
        objective_typed=objective,
        admitted_constructors=("ctor_a", "ctor_b"),
        open_obstructions=(hint,),
        demand_set=(demand,),
        kill_conditions=("kill_timeout",),
        required_reply_fields=DEFAULT_REQUIRED_REPLY_FIELDS,
    )

    artifact = compile_prompt_artifact(
        regime_kind="fence_only",
        regime_definition_bytes=regime_bytes,
        prompt_body_bytes=prompt_body,
        objective_typed=objective,
        admitted_constructors=("ctor_a", "ctor_b"),
        open_obstructions=(hint,),
        demand_set=(demand,),
        kill_conditions=("kill_timeout",),
        required_reply_fields=DEFAULT_REQUIRED_REPLY_FIELDS,
        residual_colour=ResidualColour.OPEN,
    )

    assert artifact.schema_version == PROMPT_ARTIFACT_SCHEMA
    assert artifact.regime_kind == "fence_only"
    assert artifact.authority_effect == "None"
    assert artifact.prompt_artifact_id.startswith("sha256:") or len(artifact.prompt_artifact_id) == 64

    # Body rendering includes key sections
    body_text = prompt_body.decode("utf-8")
    assert "STRUCTURED OBJECTIVE" in body_text
    assert "Fix syntax" in body_text
    assert "obs_01" in body_text
    assert "dem_01" in body_text

    # Content bindings
    content_sha, content_len = prompt_artifact_to_content_binding(artifact)
    assert len(content_sha) == 64
    assert content_len == len(prompt_body)

    turn_sha, turn_len = prompt_artifact_to_turn_content_binding(artifact)
    assert turn_sha == content_sha
    assert turn_len == content_len

    # Payload building
    payload = build_payload_from_prompt_artifact(artifact, task_id="task_123")
    assert str(payload.task_id) == "task_123"
    assert str(payload.prompt_artifact_id) == artifact.prompt_artifact_id


def test_elimination_receipt_lifecycle() -> None:
    """Test EliminationReceiptV1 creation, formatting, rendering, and parsing."""
    packet_id = "a" * 64
    evidence_root = "b" * 64

    # Case 1: Closed residual colour without dual witness
    receipt = create_elimination_receipt(
        packet_id=packet_id,
        prior_residual_colour=ResidualColour.OPEN,
        new_residual_colour=ResidualColour.CLOSED,
        evidence_root=evidence_root,
        eliminated_obstruction_ids=("obs_01", "obs_02"),
    )

    assert receipt.schema_version == ELIMINATION_RECEIPT_SCHEMA
    assert receipt.packet_id == packet_id
    assert receipt.evidence_root == evidence_root
    assert receipt.prior_residual_colour == "Open"
    assert receipt.new_residual_colour == "Closed"
    assert receipt.eliminated_obstruction_ids == ("obs_01", "obs_02")
    assert receipt.authority_effect == "None"

    # Render as markdown block
    rendered = render_elimination_receipt_block(receipt)
    assert "```elimination_receipt" in rendered
    assert "ELIMINATED: obs_01, obs_02" in rendered
    assert "PRIOR_RESIDUAL_COLOUR: Open" in rendered
    assert "NEW_RESIDUAL_COLOUR: Closed" in rendered

    # Parse roundtrip
    parsed = parse_elimination_receipt_block(rendered)
    assert parsed is not None
    assert parsed["ELIMINATED"] == "obs_01, obs_02"
    assert parsed["PRIOR_RESIDUAL_COLOUR"] == "Open"
    assert parsed["NEW_RESIDUAL_COLOUR"] == "Closed"
    assert parsed["EVIDENCE_ROOT"] == evidence_root
    assert parsed["AUTHORITY_EFFECT"] == "None"

    # Case 2: Exact residual colour with dual witness reference
    dual_ref = "c" * 64
    receipt_exact = create_elimination_receipt(
        packet_id=packet_id,
        prior_residual_colour=ResidualColour.OPEN,
        new_residual_colour=ResidualColour.EXACT,
        evidence_root=evidence_root,
        eliminated_obstruction_ids=("obs_01", "obs_02"),
        dual_witness_ref=dual_ref,
    )
    assert receipt_exact.new_residual_colour == "Exact"
    assert receipt_exact.dual_witness_ref == dual_ref
