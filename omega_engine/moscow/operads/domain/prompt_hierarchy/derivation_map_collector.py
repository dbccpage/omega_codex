"""Prompt Hierarchy domain service for declared composition preflight.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from typing import Any

from omega_engine.moscow.operads.domain.operad import (
    ColouredOperad,
    ColourSignature,
    OperationId,
    OperationSignature,
)

from .derivation_map_operad_report import DerivationMapOperadReport
from .prompt_gate_evaluator import evaluate_prompt_gates
from .prompt_tree_node import PromptTreeNode


class DerivationMapCollector:
    """Collects every prompt's operad operation and bound antibodies across a derivation map."""

    @staticmethod
    def collect(
        nodes: Sequence[PromptTreeNode],
        payloads_by_uri: Mapping[str, Mapping[str, Any]],
        *,
        admitted_antibody_ids: Sequence[str] = (),
        host_danger_signals: Sequence[str] = (),
        custom_detectors: Mapping[str, Callable[[Any], bool]] | None = None,
        trusted_slot_pins_by_uri: Mapping[str, Mapping[str, Any]] | None = None,
        trusted_witnesses_by_uri: Mapping[str, Mapping[str, Any]] | None = None,
    ) -> DerivationMapOperadReport:
        """Collect every prompt's operad operation and bound antibodies across a derivation map.

        1. Verifies every prompt node in `nodes` declares a non-null `operad_binding`.
        2. Registers each operation into a `ColouredOperad` and sequentially composes
           stage operations where the output colour of stage k matches a source slot of stage k+1.
        3. Evaluates every prompt's anti-ops, antibodies, and degree-of-freedom locks against
           its payload in `payloads_by_uri`, ensuring zero residual degrees of freedom across
           the entire derivation chain.
        """
        if not nodes:
            return DerivationMapOperadReport(
                prompt_uris=(),
                operation_ids=(),
                composite_signature="",
                total_locked_constraints=0,
                residual_degrees_of_freedom=0,
                collected_antibody_ids=(),
                collected_anti_op_ids=(),
                status="REFUSED",
                refusal_code="EMPTY_DERIVATION_MAP",
                refusal_message="Derivation map must contain at least one prompt node",
            )

        operad = ColouredOperad()
        operad.ensure_units().unwrap()

        prompt_uris: list[str] = []
        operation_ids: list[str] = []
        collected_antibodies: list[str] = []
        collected_anti_ops: list[str] = []
        total_locked = 0
        total_residual_dof = 0
        signatures: list[OperationSignature] = []

        for node in nodes:
            prompt_uris.append(node.uri.raw_uri)
            for op in node.anti_ops:
                if op.op_id not in collected_anti_ops:
                    collected_anti_ops.append(op.op_id)
            for ab in node.antibodies:
                if ab.antibody_id not in collected_antibodies:
                    collected_antibodies.append(ab.antibody_id)

            if node.operad_binding is None:
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature="",
                    total_locked_constraints=total_locked,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=tuple(collected_antibodies),
                    collected_anti_op_ids=tuple(collected_anti_ops),
                    status="REFUSED",
                    refusal_code="MISSING_PROMPT_OPERAD_BINDING",
                    refusal_message=f"Prompt {node.uri.raw_uri} has no bound operad signature",
                )

            ob = node.operad_binding
            op_sig = OperationSignature(
                op_id=OperationId(ob.operation_id),
                signature=ColourSignature(source=ob.source_colours, target=ob.target_colour),
                equivariant=ob.equivariant,
                residual_effect=ob.residual_effect,
            )
            registered = operad.add_operation(op_sig)
            if registered.is_err:
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature="",
                    total_locked_constraints=total_locked,
                    residual_degrees_of_freedom=ob.locked_constraint_count,
                    collected_antibody_ids=tuple(collected_antibodies),
                    collected_anti_op_ids=tuple(collected_anti_ops),
                    status="REFUSED",
                    refusal_code="CONFLICTING_OPERATION_DECLARATION",
                    refusal_message=str(registered.error),
                )
            signatures.append(op_sig)
            operation_ids.append(ob.operation_id)
            total_locked += ob.locked_constraint_count

            payload = payloads_by_uri.get(node.uri.raw_uri)
            if payload is None:
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature="",
                    total_locked_constraints=total_locked,
                    residual_degrees_of_freedom=ob.locked_constraint_count,
                    collected_antibody_ids=tuple(collected_antibodies),
                    collected_anti_op_ids=tuple(collected_anti_ops),
                    status="REFUSED",
                    refusal_code="MISSING_PROMPT_PAYLOAD",
                    refusal_message=f"Missing payload for prompt {node.uri.raw_uri}",
                )

            receipt = evaluate_prompt_gates(
                node,
                payload,
                admitted_antibody_ids=admitted_antibody_ids,
                host_danger_signals=host_danger_signals,
                custom_detectors=custom_detectors,
                trusted_slot_pins=(trusted_slot_pins_by_uri or {}).get(node.uri.raw_uri),
                trusted_witnesses=(trusted_witnesses_by_uri or {}).get(node.uri.raw_uri),
            )
            total_residual_dof += receipt.residual_degrees_of_freedom
            if not receipt.passed:
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature="",
                    total_locked_constraints=total_locked,
                    residual_degrees_of_freedom=total_residual_dof,
                    collected_antibody_ids=tuple(collected_antibodies),
                    collected_anti_op_ids=tuple(collected_anti_ops),
                    status="REFUSED",
                    refusal_code=receipt.refusal_code,
                    refusal_message=receipt.refusal_message,
                )

        # Compose the collected stage operads from first to last:
        # Stage k produces target colour C_k, which plugs into the matching source slot of Stage k+1.
        accumulated = signatures[0]
        for next_sig in signatures[1:]:
            slot_idx = next(
                (idx for idx, src_c in enumerate(next_sig.source) if src_c == accumulated.target),
                None,
            )
            if slot_idx is None:
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature=str(accumulated.signature),
                    total_locked_constraints=total_locked,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=tuple(collected_antibodies),
                    collected_anti_op_ids=tuple(collected_anti_ops),
                    status="REFUSED",
                    refusal_code="OPERAD_COMPOSITION_TYPE_MISMATCH",
                    refusal_message=(
                        f"Operation {next_sig.op_id} source colours {next_sig.source_colours} "
                        f"cannot accept output colour {accumulated.target_colour!r} from {accumulated.op_id}"
                    ),
                )
            comp_res = operad.partial_compose(next_sig, accumulated, slot_idx)
            if comp_res.is_err:
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature=str(accumulated.signature),
                    total_locked_constraints=total_locked,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=tuple(collected_antibodies),
                    collected_anti_op_ids=tuple(collected_anti_ops),
                    status="REFUSED",
                    refusal_code="OPERAD_COMPOSITION_ERROR",
                    refusal_message=str(comp_res.error),
                )
            accumulated = comp_res.value

        return DerivationMapOperadReport(
            prompt_uris=tuple(prompt_uris),
            operation_ids=tuple(operation_ids),
            composite_signature=str(accumulated.signature),
            total_locked_constraints=total_locked,
            residual_degrees_of_freedom=total_residual_dof,
            collected_antibody_ids=tuple(collected_antibodies),
            collected_anti_op_ids=tuple(collected_anti_ops),
            status="PASS",
        )


def collect_derivation_map_operads(
    nodes: Sequence[PromptTreeNode],
    payloads_by_uri: Mapping[str, Mapping[str, Any]],
    *,
    admitted_antibody_ids: Sequence[str] = (),
    host_danger_signals: Sequence[str] = (),
    custom_detectors: Mapping[str, Callable[[Any], bool]] | None = None,
    trusted_slot_pins_by_uri: Mapping[str, Mapping[str, Any]] | None = None,
    trusted_witnesses_by_uri: Mapping[str, Mapping[str, Any]] | None = None,
) -> DerivationMapOperadReport:
    return DerivationMapCollector.collect(
        nodes,
        payloads_by_uri,
        admitted_antibody_ids=admitted_antibody_ids,
        host_danger_signals=host_danger_signals,
        custom_detectors=custom_detectors,
        trusted_slot_pins_by_uri=trusted_slot_pins_by_uri,
        trusted_witnesses_by_uri=trusted_witnesses_by_uri,
    )


__all__ = ["DerivationMapCollector", "collect_derivation_map_operads"]
