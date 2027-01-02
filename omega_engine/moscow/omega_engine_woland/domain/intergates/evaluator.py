"""evaluator.py
============

Evaluator engine for the 10 PFP Intergate transition dynamics and curvature obstructions.

Governing Epic: EPIC-OE-WOLAND-002
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Callable, Dict, Mapping, Optional, Sequence

from omega_engine_woland.domain.intergates.intergate_loader import (
    load_intergate_specs,
)
from omega_engine_woland.domain.intergates.models import (
    CurvatureObstruction,
    IntergateEvaluationResult,
    IntergateSpec,
)
from omega_engine_woland.domain.intergates.payload_contract import (
    LEGACY_DIAGNOSTIC_PROFILE,
    MEASURED_SOURCE_CONTRACT_PROFILE,
    SOURCE_CONTRACT_PROFILES,
    validate_payload,
)
from omega_engine_woland.domain.native import NativeOperationPort


class IntergateEvaluator:
    """Evaluates transition dynamics across the 10 PFP intergates."""

    def __init__(self, specs: Optional[Dict[str, IntergateSpec]] = None, *,
                 native_evaluator: Callable[[str, dict, Sequence[str]], Mapping[str, Any]] | None = None, native_support: NativeOperationPort | None = None) -> None:
        self._native_support = native_support
        self._specs = load_intergate_specs() if specs is None else specs
        self._native_evaluator = native_evaluator
        self.last_native_result: dict[str, Any] | None = None

    def specification_digests(self) -> dict[str, str]:
        """Digests of the captured YAML bytes parsed into this evaluator."""
        return {spec.source_file: spec.source_sha256 for spec in self._specs.values()}

    def get_spec(self, intergate_id_or_edge: str) -> Optional[IntergateSpec]:
        """Resolve an intergate spec by ID or transition edge."""
        if intergate_id_or_edge in self._specs:
            return self._specs[intergate_id_or_edge]

        # Try matching by transition from/to (e.g. 'PFP-01->PFP-02')
        for spec in self._specs.values():
            edge = f"{spec.transition_from}->{spec.transition_to}"
            if intergate_id_or_edge in (edge, spec.name):
                return spec
        return None

    def evaluate_transition(
        self,
        intergate_id: str,
        payload: Dict[str, Any],
        history_edges: Sequence[str] = (),
    ) -> IntergateEvaluationResult:
        """Evaluate an intergate transition against declared invariants.

        Args:
            intergate_id: The ID of the intergate (e.g. 'PFP-IG-01-FLOW-BAND').
            payload: Dynamic carrier metrics and audit flags for the transition.
            history_edges: Prior transition edge identifiers to check for curvature cycling.

        Returns:
            An IntergateEvaluationResult with PASS, BLOCKED, or DIVERTED status.
        """
        self.last_native_result = None
        spec = self._specs.get(intergate_id)
        if spec is None:
            return IntergateEvaluationResult(
                intergate_id=intergate_id,
                status="BLOCKED",
                transition_from="UNKNOWN",
                transition_to="UNKNOWN",
                cognitive_vector="UNRESOLVED",
                curvature_obstruction=CurvatureObstruction(detected=False),
                refusal_code="INTERGATE_SPEC_NOT_FOUND",
                diagnostics=f"No intergate specification found for ID '{intergate_id}'",
                witness="intergate_spec_missing",
            )

        if type(payload) is not dict or (
            "residual_descent_observed" in payload
            and type(payload["residual_descent_observed"]) is not bool
        ):
            return self._blocked(spec, "INTERGATE_PAYLOAD_INVALID", "Invalid payload or descent flag")
        if type(history_edges) not in (list, tuple) or not all(type(edge) is str for edge in history_edges):
            return self._blocked(spec, "INTERGATE_PAYLOAD_INVALID", "History must be a sequence of edges")
        if "contract_profile" in payload and payload["contract_profile"] != LEGACY_DIAGNOSTIC_PROFILE:
            if payload["contract_profile"] not in SOURCE_CONTRACT_PROFILES:
                return self._blocked(spec, "INTERGATE_CONTRACT_PROFILE_UNSUPPORTED", "Unknown explicit contract profile")
            if self._native_evaluator is None:
                return self._blocked(spec, "INTERGATE_NATIVE_REQUIRED", "Source-contract evaluation requires the configured native owner")
            defect = validate_payload(spec.intergate_id, payload)
            if defect:
                return self._blocked(spec, "INTERGATE_PAYLOAD_INVALID", defect)
            return self._evaluate_source_profile(spec, payload, history_edges)

        return self._evaluate_legacy_natively(spec, payload, history_edges)

    def _evaluate_legacy_natively(self, spec, payload, history_edges):
        """The legacy diagnostic predicates are owned by ``omega_woland::intergates``.

        Python never re-decides them: the payload goes to the native
        ``gate_evaluate`` support operation, whose numbers are exact decimal
        rationals, and the checked native answer is returned. Without a native
        support port the transition is BLOCKED, never evaluated in Python.
        """
        if self._native_support is None:
            return self._blocked(spec, "INTERGATE_NATIVE_UNAVAILABLE", "Native support port is not configured")
        from omega_engine_woland.domain.native import invoke
        from omega_engine_operations.domain.rop.result import Err

        try:
            reply = invoke(self._native_support, "gate_evaluate", gate_id=spec.intergate_id,
                           payload=payload, history_edges=list(history_edges))
            if isinstance(reply, Err):
                return self._blocked(spec, "INTERGATE_NATIVE_UNAVAILABLE",
                                     f"{reply.error.code}: {reply.error.message}")
            result = reply.value
            status = result.get("status")
            diverted = {"PFP-IG-06-AFFECTIVE-DEESCALATION": "PFP-08-BEZDOMNY"}.get(spec.intergate_id)
            targets = {spec.transition_to, "PFP-11-STRAVINSKY"} | ({diverted} if diverted else set())
            curvature = result["curvature_obstruction"]
            if (result.get("intergate_id") != spec.intergate_id
                    or result.get("specification_sha256") != "sha256:" + spec.source_sha256
                    or result.get("transition_from") != spec.transition_from
                    or result.get("transition_to") not in targets
                    or result.get("authority_effect") != "None" or result.get("can_authorize") is not False
                    or status not in ("PASS", "BLOCKED", "DIVERTED")
                    or (status == "PASS") != (result.get("refusal_code") is None)
                    or type(curvature.get("detected")) is not bool
                    or type(curvature.get("holonomy_norm")) is not int):
                return self._blocked(spec, "INTERGATE_NATIVE_PROFILE_MISMATCH",
                                     "Native result does not bind the selected intergate")
            observed = IntergateEvaluationResult(
                intergate_id=spec.intergate_id, status=status,
                transition_from=result["transition_from"], transition_to=result["transition_to"],
                cognitive_vector=result["cognitive_vector"],
                curvature_obstruction=CurvatureObstruction(**{**curvature, "loop_edges": tuple(curvature["loop_edges"])}),
                refusal_code=result["refusal_code"], diagnostics=result["diagnostics"], witness=result["witness"])
        except (ValueError, TypeError, KeyError, AttributeError) as error:
            return self._blocked(spec, "INTERGATE_NATIVE_UNAVAILABLE", str(error))
        import json

        self.last_native_result = json.loads(json.dumps(result, allow_nan=False, ensure_ascii=True))
        return observed

    @staticmethod
    def _blocked(spec: IntergateSpec, code: str, reason: str) -> IntergateEvaluationResult:
        return IntergateEvaluationResult(
            intergate_id=spec.intergate_id, status="BLOCKED",
            transition_from=spec.transition_from, transition_to=spec.transition_to,
            cognitive_vector=spec.cognitive_vector,
            curvature_obstruction=CurvatureObstruction(detected=False),
            refusal_code=code, diagnostics=reason, witness=code.lower(),
        )

    def _evaluate_source_profile(self, spec, payload, history_edges):
        """Translate a checked native result; never fall back to legacy predicates."""
        import json
        import re

        try:
            result = self._native_evaluator(spec.intergate_id, payload, history_edges)
            status, refusal = result.get("status"), result.get("refusal_code")
            expected_target = "PFP-11-STRAVINSKY" if status == "DIVERTED" else spec.transition_to
            allowed_statuses = (("PASS", "HOLD", "BLOCKED", "DIVERTED")
                if payload["contract_profile"] == MEASURED_SOURCE_CONTRACT_PROFILE else ("PASS", "BLOCKED", "DIVERTED"))
            if (result.get("contract_profile") != payload["contract_profile"]
                    or result.get("specification_sha256") != "sha256:" + spec.source_sha256
                    or result.get("intergate_id") != spec.intergate_id
                    or result.get("transition_from") != spec.transition_from
                    or result.get("transition_to") != expected_target
                    or result.get("authority_effect") != "None" or result.get("can_authorize") is not False
                    or type(result.get("source_profile_sha256")) is not str
                    or re.fullmatch(r"sha256:[0-9a-f]{64}", result["source_profile_sha256"]) is None
                    or status not in allowed_statuses
                    or (status == "PASS" and refusal is not None)
                    or (status != "PASS" and (type(refusal) is not str or not refusal.strip()))):
                return self._blocked(spec, "INTERGATE_NATIVE_PROFILE_MISMATCH", "Native result does not bind the selected finite source contract")
            curvature = result["curvature_obstruction"]
            if (type(curvature["detected"]) is not bool
                    or curvature["detected"] != (status == "DIVERTED")
                    or status == "DIVERTED" and refusal != "CURVATURE_OBSTRUCTION_DETECTED"):
                raise ValueError("Malformed native curvature observation")
            if status == "HOLD":
                missing = result.get("missing_inputs")
                if (type(missing) is not list or not missing
                        or any(type(item) is not str or not item.strip() for item in missing)):
                    return self._blocked(spec, "INTERGATE_NATIVE_PROFILE_MISMATCH",
                        "HOLD requires the exact absent source observations")
            observed = IntergateEvaluationResult(intergate_id=spec.intergate_id, status=result["status"],
                transition_from=result["transition_from"], transition_to=result["transition_to"],
                cognitive_vector=result["cognitive_vector"],
                curvature_obstruction=CurvatureObstruction(**{**curvature, "loop_edges": tuple(curvature["loop_edges"])}),
                refusal_code=result["refusal_code"], diagnostics=result["diagnostics"], witness=result["witness"])
            self.last_native_result = json.loads(json.dumps(result, allow_nan=False, ensure_ascii=True))
            return observed
        except (OSError, ValueError, TypeError, KeyError, AttributeError, RuntimeError) as error:
            return self._blocked(spec, "INTERGATE_NATIVE_UNAVAILABLE", str(error))
