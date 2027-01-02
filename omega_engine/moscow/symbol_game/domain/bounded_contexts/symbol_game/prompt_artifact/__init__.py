"""Prompt artifact capability package.

AuthorityEffect: None.

Decomposed domain architecture separating value objects, entity root,
presenters, and compilers for PromptArtifact and EliminationReceipt.
"""

from __future__ import annotations

from importlib import import_module
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from omega_engine_pfp.domain.value_objects.wire_keys import (
        REGIME_KINDS,
        RESIDUAL_COLOURS,
    )
    from .compiler import (
        build_payload_from_prompt_artifact,
        compile_prompt_artifact,
        create_elimination_receipt,
        prompt_artifact_to_content_binding,
        prompt_artifact_to_turn_content_binding,
    )
    from .constants import (
        AUTHORITY_EFFECT_NONE,
        DEFAULT_REQUIRED_FIELDS,
        DEFAULT_REQUIRED_REPLY_FIELDS,
        ELIMINATION_RECEIPT_DOMAIN,
        ELIMINATION_RECEIPT_FAMILY,
        ELIMINATION_RECEIPT_SCHEMA,
        PAYLOAD_DOMAIN,
        PROMPT_ARTIFACT_FAMILY,
        PROMPT_ARTIFACT_SCHEMA,
        REGIME_DOMAIN,
    )
    from .entity import (
        ELIMINATION_RECEIPT_WIRE_FIELDS,
        PROMPT_ARTIFACT_WIRE_FIELDS,
        EliminationReceiptV1,
        EliminationReceiptWireKey,
        PromptArtifactV1,
        PromptArtifactWireKey,
    )
    from .presenter import (
        parse_elimination_receipt_block,
        render_elimination_receipt_block,
        render_prompt_body,
    )
    from .value_objects import (
        DEMAND_ITEM_WIRE_FIELDS,
        OBJECTIVE_TYPED_WIRE_FIELDS,
        OBSTRUCTION_HINT_WIRE_FIELDS,
        DemandItemV1,
        DemandItemWireKey,
        ObjectiveTypedV1,
        ObjectiveTypedWireKey,
        ObstructionHintV1,
        ObstructionHintWireKey,
    )

_EXPORTS: dict[str, tuple[str, str | None]] = {
    "AUTHORITY_EFFECT_NONE": (".constants", "AUTHORITY_EFFECT_NONE"),
    "DEFAULT_REQUIRED_FIELDS": (".constants", "DEFAULT_REQUIRED_FIELDS"),
    "DEFAULT_REQUIRED_REPLY_FIELDS": (".constants", "DEFAULT_REQUIRED_REPLY_FIELDS"),
    "DEMAND_ITEM_WIRE_FIELDS": (".value_objects", "DEMAND_ITEM_WIRE_FIELDS"),
    "DemandItemV1": (".value_objects", "DemandItemV1"),
    "DemandItemWireKey": (".value_objects", "DemandItemWireKey"),
    "ELIMINATION_RECEIPT_DOMAIN": (".constants", "ELIMINATION_RECEIPT_DOMAIN"),
    "ELIMINATION_RECEIPT_FAMILY": (".constants", "ELIMINATION_RECEIPT_FAMILY"),
    "ELIMINATION_RECEIPT_SCHEMA": (".constants", "ELIMINATION_RECEIPT_SCHEMA"),
    "ELIMINATION_RECEIPT_WIRE_FIELDS": (".entity", "ELIMINATION_RECEIPT_WIRE_FIELDS"),
    "EliminationReceiptV1": (".entity", "EliminationReceiptV1"),
    "EliminationReceiptWireKey": (".entity", "EliminationReceiptWireKey"),
    "OBJECTIVE_TYPED_WIRE_FIELDS": (".value_objects", "OBJECTIVE_TYPED_WIRE_FIELDS"),
    "OBSTRUCTION_HINT_WIRE_FIELDS": (".value_objects", "OBSTRUCTION_HINT_WIRE_FIELDS"),
    "ObjectiveTypedV1": (".value_objects", "ObjectiveTypedV1"),
    "ObjectiveTypedWireKey": (".value_objects", "ObjectiveTypedWireKey"),
    "ObstructionHintV1": (".value_objects", "ObstructionHintV1"),
    "ObstructionHintWireKey": (".value_objects", "ObstructionHintWireKey"),
    "PAYLOAD_DOMAIN": (".constants", "PAYLOAD_DOMAIN"),
    "PROMPT_ARTIFACT_FAMILY": (".constants", "PROMPT_ARTIFACT_FAMILY"),
    "PROMPT_ARTIFACT_SCHEMA": (".constants", "PROMPT_ARTIFACT_SCHEMA"),
    "PROMPT_ARTIFACT_WIRE_FIELDS": (".entity", "PROMPT_ARTIFACT_WIRE_FIELDS"),
    "PromptArtifactV1": (".entity", "PromptArtifactV1"),
    "PromptArtifactWireKey": (".entity", "PromptArtifactWireKey"),
    "REGIME_DOMAIN": (".constants", "REGIME_DOMAIN"),
    "REGIME_KINDS": ("omega_engine_pfp.domain.value_objects.wire_keys", "REGIME_KINDS"),
    "RESIDUAL_COLOURS": ("omega_engine_pfp.domain.value_objects.wire_keys", "RESIDUAL_COLOURS"),
    "build_payload_from_prompt_artifact": (".compiler", "build_payload_from_prompt_artifact"),
    "compile_prompt_artifact": (".compiler", "compile_prompt_artifact"),
    "create_elimination_receipt": (".compiler", "create_elimination_receipt"),
    "parse_elimination_receipt_block": (".presenter", "parse_elimination_receipt_block"),
    "prompt_artifact_to_content_binding": (".compiler", "prompt_artifact_to_content_binding"),
    "prompt_artifact_to_turn_content_binding": (".compiler", "prompt_artifact_to_turn_content_binding"),
    "render_elimination_receipt_block": (".presenter", "render_elimination_receipt_block"),
    "render_prompt_body": (".presenter", "render_prompt_body"),
}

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


def __getattr__(name: str) -> Any:
    if name not in _EXPORTS:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    module_name, attribute = _EXPORTS[name]
    module = import_module(module_name, __name__)
    value = getattr(module, attribute) if attribute is not None else module
    globals()[name] = value
    return value


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
