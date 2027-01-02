"""P2 Provenance-Gated Output Layer Use Case (PROD-P2).

Zero infrastructure imports; depends strictly on cognitive_operations domain
Result and Refusal contracts. Enforces metrological traceability, refusal of
unjustified exact numerals (REV-SMRM-P2-NUMERAL), and composed calibration
enclosure verification before any quantitative output is emitted.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol

from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Ok, Result


@dataclass(frozen=True, slots=True)
class ProvenanceMeasurementRequest:
    sensor_id: str
    sample_id: str
    indication: int
    reported_display: int
    stated_uncertainty: Fraction
    stage_radius: Fraction = Fraction(1, 10)
    indication_key: str = "indication"


class ProvenanceOutputGatePort(Protocol):
    """Port for gating quantitative outputs behind witnessed observation and calibration replay."""

    def evaluate_measurement(
        self, request: ProvenanceMeasurementRequest
    ) -> Result[dict[str, object], Refusal]: ...


def evaluate_provenance_output_gate(
    request: ProvenanceMeasurementRequest,
    gate: ProvenanceOutputGatePort,
) -> Result[dict[str, object], Refusal]:
    """Run the P2 provenance-gated output check on a measurement request."""
    if not request.sensor_id.strip() or not request.sample_id.strip():
        return Err(
            Refusal(
                RefusalCode.EMPTY_SUBJECT_PATH,
                "sensor_id and sample_id must be non-empty",
            )
        )
    return gate.evaluate_measurement(request)
