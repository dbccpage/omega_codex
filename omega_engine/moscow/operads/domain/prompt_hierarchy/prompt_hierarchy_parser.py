"""Pure input mapper for the Prompt Hierarchy bounded context.

PH-PARSE-01: a present malformed declaration never becomes an absent gate.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Mapping
from typing import Any

from .anti_op_binding import AntiOpBinding
from .antibody_binding import AntibodyBinding
from .immune_fence_binding import ImmuneFenceBinding
from .operad_prompt_binding import OperadPromptBinding
from .prompt_tree_node import PromptTreeNode
from .prompt_uri import PromptUri


def _mapping(value: Any, name: str) -> Mapping[str, Any]:
    if not isinstance(value, Mapping) or any(type(k) is not str for k in value):
        raise ValueError(f"PROMPT_BINDING_INVALID: {name} must be a string-keyed mapping")
    return value


def _text(value: Any, name: str) -> str:
    if type(value) is not str:
        raise ValueError(f"PROMPT_BINDING_INVALID: {name} must be text")
    return value


def _array(value: Any, name: str) -> tuple[Any, ...]:
    if not isinstance(value, (tuple, list)):
        raise ValueError(f"PROMPT_BINDING_INVALID: {name} must be an array")
    return tuple(value)


class PromptHierarchyParser:
    """Maps already-decoded bindings to validated domain snapshots."""

    @staticmethod
    def parse_uri(uri_str: str) -> PromptUri:
        return PromptUri.parse(uri_str)

    @staticmethod
    def load_from_binding_dict(
        data: Mapping[str, Any], *, source_file: str | None = None
    ) -> PromptTreeNode:
        data = _mapping(data, "prompt binding")
        if "prompt_uri" not in data:
            raise ValueError("PROMPT_BINDING_INVALID: prompt_uri is required")
        uri = PromptUri.parse(_text(data["prompt_uri"], "prompt_uri"))
        title = _text(data.get("title", uri.prompt_id), "title")
        description = _text(data.get("description", ""), "description")
        if data.get("authority_effect", "None") != "None":
            raise ValueError("AuthorityEffect must be 'None'")

        anti_ops = []
        for value in _array(data.get("oewas_anti_ops", ()), "oewas_anti_ops"):
            item = _mapping(value, "anti-op")
            if "op_id" not in item:
                raise ValueError("PROMPT_BINDING_INVALID: anti-op op_id is required")
            anti_ops.append(AntiOpBinding(
                op_id=_text(item["op_id"], "op_id"),
                inspects_slot=_text(item.get("inspects_slot", "candidate_text"), "inspects_slot"),
                refusal_code=_text(item.get("refusal_code", "ANTI_OP_VIOLATION"), "refusal_code"),
                description=_text(item.get("description", ""), "anti-op description"),
            ))

        antibodies = []
        for value in _array(data.get("oeeis_antibodies", ()), "oeeis_antibodies"):
            item = _mapping(value, "antibody")
            if "antibody_id" not in item:
                raise ValueError("PROMPT_BINDING_INVALID: antibody_id is required")
            antibodies.append(AntibodyBinding(
                antibody_id=_text(item["antibody_id"], "antibody_id"),
                signal1_epitope=_text(item.get("signal1_epitope", ""), "signal1_epitope"),
                signal2_required_danger=_text(item.get("signal2_required_danger", ""), "signal2_required_danger"),
                minimum_status=_text(item.get("minimum_status", "admitted"), "minimum_status"),
                description=_text(item.get("description", ""), "antibody description"),
            ))

        operad_binding = None
        raw = data.get("operad_binding")
        if raw is not None:
            raw = _mapping(raw, "operad_binding")
            if "operation_id" not in raw or "target_colour" not in raw:
                raise ValueError("OPERAD_BINDING_INVALID: operation_id and target_colour are required")
            operad_binding = OperadPromptBinding(
                operation_id=_text(raw["operation_id"], "operation_id"),
                source_colours=_array(raw.get("source_colours", ()), "source_colours"),
                target_colour=_text(raw["target_colour"], "target_colour"),
                slot_to_colour=_mapping(raw.get("slot_to_colour", {}), "slot_to_colour"),
                required_slot_pins=_array(raw.get("required_slot_pins", ()), "required_slot_pins"),
                cross_slot_equality_groups=_array(raw.get("cross_slot_equality_groups", ()), "cross_slot_equality_groups"),
                required_boundary_witness_slots=_array(raw.get("required_boundary_witness_slots", ()), "required_boundary_witness_slots"),
                equivariant=raw.get("equivariant", False),
                residual_effect=_text(raw.get("residual_effect", "contractive"), "residual_effect"),
            )

        immune_fence = None
        if data.get("immune_fence") is not None:
            raw_fence = _mapping(data["immune_fence"], "immune_fence")
            try:
                immune_fence = ImmuneFenceBinding(**raw_fence)
            except TypeError as error:
                raise ValueError("IMMUNE_BINDING_INVALID: invalid fields") from error
        return PromptTreeNode(
            uri=uri, title=title, description=description, anti_ops=tuple(anti_ops),
            antibodies=tuple(antibodies), source_file=source_file,
            immune_fence=immune_fence, operad_binding=operad_binding,
        )


def parse_prompt_uri(uri_str: str) -> PromptUri:
    return PromptHierarchyParser.parse_uri(uri_str)


def load_prompt_node_from_binding_dict(
    data: Mapping[str, Any], *, source_file: str | None = None
) -> PromptTreeNode:
    return PromptHierarchyParser.load_from_binding_dict(data, source_file=source_file)


__all__ = ["PromptHierarchyParser", "load_prompt_node_from_binding_dict", "parse_prompt_uri"]
