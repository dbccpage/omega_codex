"""Runtime action adapter for omega_engine_operads using the OEOS native process seam.

Invocation and convenience methods return the complete railway outcome, not
bare action results. Callers retain that record before inspecting its payload.
AuthorityEffect: None (const).
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from pathlib import Path
import threading
from typing import Any

from omega_engine_operating_system.adapters.rust_host import ffi as native_host
from omega_engine_operations.domain.rop.result import Refusal, Result


def find_omega_symbol_game_binary() -> Path:
    """Locate the native executable by delegating to the canonical OEOS seam."""
    from omega_engine_operating_system.adapters.rust_host.ffi import (
        locate_host_binary,
    )

    located = locate_host_binary()
    if located.is_err:
        refusal = located.unwrap_err()
        raise FileNotFoundError(
            f"{getattr(refusal, 'code', 'HOST_BINARY_NOT_FOUND')}: "
            f"{getattr(refusal, 'message', refusal)}"
        )
    return located.unwrap().binary


class RustOperadHost:
    """Thin Python interface over omega_operads and omega_operad_theory via the OEOS host."""

    def __init__(self, binary_path: str | Path | None = None) -> None:
        if binary_path is not None:
            self._binary_path = Path(binary_path).resolve()
        else:
            self._binary_path = find_omega_symbol_game_binary()
        self._host = native_host.RustSymbolGameHost(
            binary=self._binary_path, timeout_seconds=30
        )

    @property
    def binary_path(self) -> Path:
        return self._binary_path

    def invoke_runtime(
        self, action: str, payload: Any
    ) -> Result[Mapping[str, Any], Refusal]:
        """Return the canonical seam's full per-call outcome or typed refusal."""
        return self._host.invoke_runtime(action, payload)

    def invoke(self, action: str, payload: Any) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch without extracting or relabeling the native outcome."""
        return self.invoke_runtime(action, payload)

    # ------------------------------------------------------------------
    # omega_operads actions (dispatched via port_host / ports)
    # ------------------------------------------------------------------

    def workflow_substitute(
        self,
        theta: Mapping[str, Any],
        slot: int | str,
        phi: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch planar operad substitution theta o_slot phi to omega_operads."""
        payload = {
            "theta": dict(theta),
            "slot": slot,
            "phi": dict(phi),
        }
        return self.invoke_runtime("workflow_substitute", payload)

    def workflow_validate(
        self,
        workflow: Mapping[str, Any],
        garden: Mapping[str, Mapping[str, Any]],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch workflow composition and boundary validation to omega_operads."""
        payload = {
            "workflow": dict(workflow),
            "garden": {k: dict(v) for k, v in garden.items()},
        }
        return self.invoke_runtime("workflow_validate", payload)

    def workflow_graph(
        self,
        nodes: Sequence[Mapping[str, Any]],
        edges: Sequence[Mapping[str, Any]],
        *,
        typed: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch workflow DAG topological sort, stage planning, and port contract checks."""
        payload: dict[str, Any] = {
            "nodes": [dict(n) for n in nodes],
            "edges": [dict(e) for e in edges],
        }
        if typed is not None:
            payload["typed"] = dict(typed)
        return self.invoke_runtime("workflow_graph", payload)

    def workflow_operation_v3(
        self,
        operation: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch V3 operation validation and canonicalization to omega_operads::estate."""
        return self.invoke_runtime(
            "workflow_operation_v3", {"operation": dict(operation)}
        )

    def workflow_composition_v3(
        self,
        root_operation: Mapping[str, Any],
        slot_bindings: Sequence[tuple[int, Mapping[str, Any]] | Sequence[Any]],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch strict V3 composition boundary verification to omega_operads::estate."""
        payload = {
            "root_operation": dict(root_operation),
            "slot_bindings": [
                [slot, dict(child)] for slot, child in slot_bindings
            ],
        }
        return self.invoke_runtime("workflow_composition_v3", payload)

    def skill_garden_cull(
        self,
        payload: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch skill garden cull evaluation to omega_operads::skill_garden."""
        return self.invoke_runtime("skill_garden_cull", dict(payload))

    def skill_garden_cull_file(
        self,
        request_file: str | Path,
        *,
        size: int,
        sha256: str,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch file-bound skill garden cull evaluation with size and SHA-256 verification."""
        payload = {
            "request_file": str(request_file),
            "size": size,
            "sha256": sha256,
        }
        return self.invoke_runtime("skill_garden_cull_file", payload)

    def immune_screen(
        self,
        *,
        matches: Sequence[Mapping[str, Any]],
        detector: Mapping[str, Any],
        danger: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch OEEIS immune screen danger verdict evaluation."""
        payload: dict[str, Any] = {
            "matches": [dict(m) for m in matches],
            "detector": dict(detector),
            "danger": dict(danger) if danger is not None else None,
        }
        return self.invoke_runtime("immune_screen", payload)

    def anti_skill_detect(
        self,
        payload: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Dispatch native anti-skill predicate evaluation."""
        return self.invoke_runtime("anti_skill_detect", dict(payload))

    # ------------------------------------------------------------------
    # omega_operad_theory / exact operad actions
    # ------------------------------------------------------------------

    def operad_validate_prompt(
        self,
        prompt: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Validate a ColouredOperadPrompt through the native Rust host."""
        return self.invoke_runtime("operad_validate_prompt", dict(prompt))

    def operad_graft_slot(
        self,
        outer: Mapping[str, Any],
        slot: int,
        inner: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Graft an inner OperadTree into slot of an outer OperadTree."""
        payload = {
            "outer": dict(outer),
            "slot": slot,
            "inner": dict(inner),
        }
        return self.invoke_runtime("operad_graft_slot", payload)

    def operad_evaluate_ideals(
        self,
        prompt: Mapping[str, Any],
        tree: Mapping[str, Any],
        *,
        witnesses_valid: bool,
        source_document: str | None = None,
        rational_values: Mapping[str, str] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Evaluate congruence ideals on an OperadTree."""
        payload: dict[str, Any] = {
            "prompt": dict(prompt),
            "tree": dict(tree),
            "witnesses_valid": witnesses_valid,
            "rational_values": dict(rational_values) if rational_values is not None else {},
        }
        if source_document is not None:
            payload["source_document"] = source_document
        return self.invoke_runtime("operad_evaluate_ideals", payload)

    def operad_check_annihilator(
        self,
        annihilator: Mapping[str, Any],
        candidate_bindings: Mapping[str, str],
        *,
        refutation_witness: Mapping[str, Any] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Evaluate an AnnihilatorDecoy against candidate bindings and optional refutation witness."""
        payload: dict[str, Any] = {
            "annihilator": dict(annihilator),
            "candidate_bindings": dict(candidate_bindings),
        }
        if refutation_witness is not None:
            payload["refutation_witness"] = dict(refutation_witness)
        return self.invoke_runtime("operad_check_annihilator", payload)

    def coupled_relational_operad_verify(
        self,
        *,
        free_parameter_count: int = 0,
        expected_stage1_survivors: Sequence[int] | None = None,
        expected_stage3_diamond_trees: int | None = None,
        expected_stage5_ranks: Sequence[int] | None = None,
        expected_stage5_trees: int | None = None,
        expected_stage6_ranks: Sequence[int] | None = None,
        expected_stage7_w000_schur_weyl_ranks: Sequence[int] | None = None,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Verify coupled bipartite and tripartite relational operad identities in exact Q."""
        payload: dict[str, Any] = {
            "free_parameter_count": free_parameter_count,
        }
        if expected_stage1_survivors is not None:
            payload["expected_stage1_survivors"] = list(expected_stage1_survivors)
        if expected_stage3_diamond_trees is not None:
            payload["expected_stage3_diamond_trees"] = expected_stage3_diamond_trees
        if expected_stage5_ranks is not None:
            payload["expected_stage5_ranks"] = list(expected_stage5_ranks)
        if expected_stage5_trees is not None:
            payload["expected_stage5_trees"] = expected_stage5_trees
        if expected_stage6_ranks is not None:
            payload["expected_stage6_ranks"] = list(expected_stage6_ranks)
        if expected_stage7_w000_schur_weyl_ranks is not None:
            payload["expected_stage7_w000_schur_weyl_ranks"] = list(
                expected_stage7_w000_schur_weyl_ranks
            )
        return self.invoke_runtime("coupled_relational_operad_verify", payload)


RustSymbolGameHost = RustOperadHost

_DEFAULT_HOST: RustOperadHost | None = None
_DEFAULT_HOST_LOCK = threading.Lock()


def get_default_host() -> RustOperadHost:
    """Return the singleton RustOperadHost instance."""
    global _DEFAULT_HOST
    if _DEFAULT_HOST is None:
        with _DEFAULT_HOST_LOCK:
            if _DEFAULT_HOST is None:
                _DEFAULT_HOST = RustOperadHost()
    return _DEFAULT_HOST
