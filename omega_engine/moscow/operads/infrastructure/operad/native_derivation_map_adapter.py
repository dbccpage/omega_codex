"""Adapter connecting DerivationMapVerificationPort to RustSymbolGameHost.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from typing import Any

from omega_engine_operating_system.adapters.rust_host.ffi import (
    RustSymbolGameHost,
    locate_host_binary,
)
from ...application.ports.derivation_map_verification_port import (
    DerivationMapVerificationPort,
)
from ...domain.prompt_hierarchy.derivation_map_operad_report import (
    DerivationMapOperadReport,
)
from ...domain.prompt_hierarchy.prompt_tree_node import PromptTreeNode


class NativeDerivationMapAdapter(DerivationMapVerificationPort):
    """Adapter verifying derivation map operad composition using compiled Rust."""

    def __init__(self, host: Any | None = None) -> None:
        self._host = host
        self._absent_reason: str = ""
        if self._host is None:
            try:
                loc = locate_host_binary()
                if loc.is_ok:
                    self._host = RustSymbolGameHost(loc.unwrap().binary)
                else:
                    refusal = loc.unwrap_err()
                    self._absent_reason = getattr(refusal, "message", str(refusal))
            except Exception as exc:
                self._absent_reason = str(exc)

    @property
    def has_native_host(self) -> bool:
        return self._host is not None

    def _ensure_host(self) -> Any:
        if self._host is None:
            reason = f" ({self._absent_reason})" if self._absent_reason else ""
            raise RuntimeError(
                f"NATIVE_HOST_UNAVAILABLE: Sovereign compiled Rust host required for native verification{reason}"
            )
        return self._host

    def verify_composition(
        self,
        nodes: Sequence[PromptTreeNode],
        diagnostic_report: DerivationMapOperadReport | None = None,
    ) -> DerivationMapOperadReport:
        """Verify the operadic composition of a prompt derivation map using compiled Rust.

        Sequentially substitutes stage operads through the compiled Rust
        omega_operads::planar::substitute kernel via RustSymbolGameHost FFI.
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
                verification_scope="native_verified",
            )

        prompt_uris: list[str] = []
        operation_ids: list[str] = []
        op_dicts: list[dict[str, Any]] = []

        for node in nodes:
            prompt_uris.append(node.uri.raw_uri)
            if node.operad_binding is None:
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature="",
                    total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else 0,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
                    collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
                    status="REFUSED",
                    refusal_code="MISSING_PROMPT_OPERAD_BINDING",
                    refusal_message=f"Prompt {node.uri.raw_uri} has no bound operad signature",
                    verification_scope="native_verified",
                )
            ob = node.operad_binding
            operation_ids.append(ob.operation_id)
            op_dicts.append({
                "name": ob.operation_id,
                "source_colours": list(ob.source_colours),
                "target_colour": ob.target_colour,
            })

        try:
            host = self._ensure_host()
        except RuntimeError as exc:
            return DerivationMapOperadReport(
                prompt_uris=tuple(prompt_uris),
                operation_ids=tuple(operation_ids),
                composite_signature=diagnostic_report.composite_signature if diagnostic_report else "",
                total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else 0,
                residual_degrees_of_freedom=diagnostic_report.residual_degrees_of_freedom if diagnostic_report else 1,
                collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
                collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
                status="REFUSED",
                refusal_code="NATIVE_HOST_UNAVAILABLE",
                refusal_message=str(exc),
                verification_scope="python_diagnostic",
            )

        # Base case: 1 node. Validate single operation against closed operad colours in Rust.
        if len(op_dicts) == 1:
            first_op = op_dicts[0]
            target_col = first_op["target_colour"]
            id_op = {
                "name": f"id_{target_col}",
                "source_colours": [target_col],
                "target_colour": target_col,
            }
            outcome = host.invoke_runtime(
                "workflow_substitute",
                {"theta": id_op, "phi": first_op, "slot": 0},
            )
            if outcome.is_err:
                refusal = outcome.unwrap_err()
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature="",
                    total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else 0,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
                    collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
                    status="REFUSED",
                    refusal_code="FFI_CROSSING_FAILED",
                    refusal_message=str(refusal),
                    verification_scope="native_verified",
                )
            raw = outcome.unwrap()
            res = raw.get("result", {})
            if res.get("refusal") is not None:
                ref = res["refusal"]
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature="",
                    total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else 0,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
                    collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
                    status="REFUSED",
                    refusal_code=ref.get("code", "RUST_VERIFICATION_REFUSED"),
                    refusal_message=ref.get("message", "Rust operad kernel refused single operation"),
                    verification_scope="native_verified",
                )
            comp = res.get("outcome", first_op)
            composite_sig = f"({', '.join(comp.get('source_colours', first_op['source_colours']))}) -> {comp.get('target_colour', first_op['target_colour'])}"
            is_pass = (diagnostic_report is None or diagnostic_report.passed)
            return DerivationMapOperadReport(
                prompt_uris=tuple(prompt_uris),
                operation_ids=tuple(operation_ids),
                composite_signature=composite_sig,
                total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else sum(n.operad_binding.locked_constraint_count for n in nodes if n.operad_binding),
                residual_degrees_of_freedom=diagnostic_report.residual_degrees_of_freedom if diagnostic_report else 0,
                collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
                collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
                status="PASS" if is_pass else "REFUSED",
                refusal_code=diagnostic_report.refusal_code if (diagnostic_report and not is_pass) else None,
                refusal_message=diagnostic_report.refusal_message if (diagnostic_report and not is_pass) else None,
                verification_scope="native_verified",
            )

        # Chained sequential composition: Stage k outputs C_k, plugged into source slot of Stage k+1
        accumulated = op_dicts[0]
        for next_op in op_dicts[1:]:
            slot_idx = next(
                (idx for idx, src_c in enumerate(next_op["source_colours"]) if src_c == accumulated["target_colour"]),
                None,
            )
            if slot_idx is None:
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature=f"({', '.join(accumulated['source_colours'])}) -> {accumulated['target_colour']}",
                    total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else 0,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
                    collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
                    status="REFUSED",
                    refusal_code="OPERAD_COMPOSITION_TYPE_MISMATCH",
                    refusal_message=(
                        f"Operation {next_op['name']} source colours {next_op['source_colours']} "
                        f"cannot accept output colour {accumulated['target_colour']!r} from {accumulated['name']}"
                    ),
                    verification_scope="native_verified",
                )

            outcome = host.invoke_runtime(
                "workflow_substitute",
                {"theta": next_op, "phi": accumulated, "slot": slot_idx},
            )
            if outcome.is_err:
                refusal = outcome.unwrap_err()
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature=f"({', '.join(accumulated['source_colours'])}) -> {accumulated['target_colour']}",
                    total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else 0,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
                    collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
                    status="REFUSED",
                    refusal_code="FFI_CROSSING_FAILED",
                    refusal_message=str(refusal),
                    verification_scope="native_verified",
                )
            raw = outcome.unwrap()
            res = raw.get("result", {})
            if res.get("refusal") is not None:
                ref = res["refusal"]
                return DerivationMapOperadReport(
                    prompt_uris=tuple(prompt_uris),
                    operation_ids=tuple(operation_ids),
                    composite_signature=f"({', '.join(accumulated['source_colours'])}) -> {accumulated['target_colour']}",
                    total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else 0,
                    residual_degrees_of_freedom=1,
                    collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
                    collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
                    status="REFUSED",
                    refusal_code=ref.get("code", "OPERAD_COMPOSITION_ERROR"),
                    refusal_message=ref.get("message", "Rust operad substitution refused"),
                    verification_scope="native_verified",
                )
            accumulated = res["outcome"]

        composite_sig = f"({', '.join(accumulated['source_colours'])}) -> {accumulated['target_colour']}"
        is_pass = (diagnostic_report is None or diagnostic_report.passed)
        return DerivationMapOperadReport(
            prompt_uris=tuple(prompt_uris),
            operation_ids=tuple(operation_ids),
            composite_signature=composite_sig,
            total_locked_constraints=diagnostic_report.total_locked_constraints if diagnostic_report else sum(n.operad_binding.locked_constraint_count for n in nodes if n.operad_binding),
            residual_degrees_of_freedom=diagnostic_report.residual_degrees_of_freedom if diagnostic_report else 0,
            collected_antibody_ids=diagnostic_report.collected_antibody_ids if diagnostic_report else (),
            collected_anti_op_ids=diagnostic_report.collected_anti_op_ids if diagnostic_report else (),
            status="PASS" if is_pass else "REFUSED",
            refusal_code=diagnostic_report.refusal_code if (diagnostic_report and not is_pass) else None,
            refusal_message=diagnostic_report.refusal_message if (diagnostic_report and not is_pass) else None,
            verification_scope="native_verified",
        )


__all__ = ["NativeDerivationMapAdapter"]
