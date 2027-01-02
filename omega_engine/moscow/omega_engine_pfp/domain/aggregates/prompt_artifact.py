"""Backward-compatibility forwarding module for PromptArtifact and EliminationReceipt.

AuthorityEffect: None.

The canonical implementation has been decomposed into dedicated domain modules:
- Value Objects: ``omega_engine_pfp.domain.prompt_artifact.value_objects``
- Entity Root: ``omega_engine_pfp.domain.prompt_artifact.entity``
- Presenter / Parsers: ``omega_engine_pfp.domain.prompt_artifact.presenter``
- Compiler / Factory: ``omega_engine_pfp.domain.prompt_artifact.compiler``
- Constants: ``omega_engine_pfp.domain.prompt_artifact.constants``
"""

from __future__ import annotations

from omega_engine_pfp.domain.prompt_artifact import (
    AUTHORITY_EFFECT_NONE,
    DEFAULT_REQUIRED_FIELDS,
    DEFAULT_REQUIRED_REPLY_FIELDS,
    DEMAND_ITEM_WIRE_FIELDS,
    ELIMINATION_RECEIPT_DOMAIN,
    ELIMINATION_RECEIPT_FAMILY,
    ELIMINATION_RECEIPT_SCHEMA,
    ELIMINATION_RECEIPT_WIRE_FIELDS,
    OBJECTIVE_TYPED_WIRE_FIELDS,
    OBSTRUCTION_HINT_WIRE_FIELDS,
    PAYLOAD_DOMAIN,
    PROMPT_ARTIFACT_FAMILY,
    PROMPT_ARTIFACT_SCHEMA,
    PROMPT_ARTIFACT_WIRE_FIELDS,
    REGIME_DOMAIN,
    REGIME_KINDS,
    RESIDUAL_COLOURS,
    DemandItemV1,
    DemandItemWireKey,
    EliminationReceiptV1,
    EliminationReceiptWireKey,
    ObjectiveTypedV1,
    ObjectiveTypedWireKey,
    ObstructionHintV1,
    ObstructionHintWireKey,
    PromptArtifactV1,
    PromptArtifactWireKey,
    build_payload_from_prompt_artifact,
    compile_prompt_artifact,
    create_elimination_receipt,
    parse_elimination_receipt_block,
    prompt_artifact_to_content_binding,
    prompt_artifact_to_turn_content_binding,
    render_elimination_receipt_block,
    render_prompt_body,
)

__all__ = [
    "AUTHORITY_EFFECT_NONE",
    "DEFAULT_REQUIRED_FIELDS",
    "DEFAULT_REQUIRED_REPLY_FIELDS",
    "DEMAND_ITEM_WIRE_FIELDS",
    "DemandItemV1",
    "DemandItemWireKey",
    "ELIMINATION_RECEIPT_DOMAIN",
    "ELIMINATION_RECEIPT_FAMILY",
    "ELIMINATION_RECEIPT_SCHEMA",
    "ELIMINATION_RECEIPT_WIRE_FIELDS",
    "EliminationReceiptV1",
    "EliminationReceiptWireKey",
    "OBJECTIVE_TYPED_WIRE_FIELDS",
    "OBSTRUCTION_HINT_WIRE_FIELDS",
    "ObjectiveTypedV1",
    "ObjectiveTypedWireKey",
    "ObstructionHintV1",
    "ObstructionHintWireKey",
    "PAYLOAD_DOMAIN",
    "PROMPT_ARTIFACT_FAMILY",
    "PROMPT_ARTIFACT_SCHEMA",
    "PROMPT_ARTIFACT_WIRE_FIELDS",
    "PromptArtifactV1",
    "PromptArtifactWireKey",
    "REGIME_DOMAIN",
    "REGIME_KINDS",
    "RESIDUAL_COLOURS",
    "build_payload_from_prompt_artifact",
    "compile_prompt_artifact",
    "create_elimination_receipt",
    "parse_elimination_receipt_block",
    "prompt_artifact_to_content_binding",
    "prompt_artifact_to_turn_content_binding",
    "render_elimination_receipt_block",
    "render_prompt_body",
]
