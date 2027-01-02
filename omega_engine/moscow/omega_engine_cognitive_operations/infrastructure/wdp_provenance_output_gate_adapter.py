"""Cognitive-operations binding for the P2 provenance output gate.

The gate refuses until a host action calls
``omega_wdp::measurement_packet::evaluate_quantum_measurement``.
AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal
from omega_engine_applications.wdp_products.p2_provenance_gate.adapter import (
    MEASUREMENT_PACKET_OWNER,
    WdpOutputGate,
)
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Result
from omega_engine_cognitive_operations.use_cases.provenance_output_gate import (
    ProvenanceMeasurementRequest,
)


class WdpProvenanceOutputGateAdapter:
    """Binds the product output gate to cognitive_operations without a paper import."""

    def __init__(self) -> None:
        self._gate = WdpOutputGate()

    def evaluate_measurement(
        self, request: ProvenanceMeasurementRequest
    ) -> Result[dict[str, object], Refusal]:
        gated = self._gate.gate(f"{request.sensor_id}:{request.sample_id}", request)
        if (
            not isinstance(gated, TypedRefusal)
            or gated.code != "native_owner_unexposed"
            or MEASUREMENT_PACKET_OWNER not in gated.reason
        ):
            return Err(
                Refusal(
                    RefusalCode.EXECUTION_UNAVAILABLE,
                    f"provenance gate did not expose {MEASUREMENT_PACKET_OWNER}; authority_effect=None",
                )
            )
        return Err(
            Refusal(
                RefusalCode.EXECUTION_UNAVAILABLE,
                f"{gated.code}: {gated.reason}",
            )
        )
