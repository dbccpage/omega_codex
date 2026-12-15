"""Project a bounded, explicitly encoded prompt with an unavoidable loss ledger.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operations.domain.rop.result import Ok, Refusal, Result
from omega_engine_woland.domain.evidence import ObstructionMeasurementV1, canonical_rational
from omega_engine_woland.domain.projection import (
    AdapterLossEntry,
    AdapterLossLedger,
    HumanProblemCarrier,
    NativeProjectionEvidenceV1,
    ProjectionMeasurementPort,
    ProjectionMeasurementV1,
    ProjectionRetraction,
    ProjectionStatus,
    projection_request_digest,
)


class ProjectHumanProblem:
    def __init__(self, measurement_port: ProjectionMeasurementPort) -> None:
        self._port = measurement_port

    def execute(
        self, carrier: HumanProblemCarrier, retraction: ProjectionRetraction
    ) -> Result[ProjectionMeasurementV1, Refusal]:
        if type(carrier) is not HumanProblemCarrier or type(retraction) is not ProjectionRetraction:
            raise TypeError("projection requires exact carrier and retraction value objects")
        entries = [
            AdapterLossEntry(
                "PRECISION_BOUNDARY",
                "Authored span-to-rate interpretation is unverified semantic context; exact rational coordinates certify only the declared finite encoding, with coordinate l1 normal norms and no quantum trace-norm claim.",
            )
        ]
        source = carrier.prompt.encode("utf-8")
        position = 0
        for span in carrier.source_spans:
            if position < span.start:
                entries.append(
                    AdapterLossEntry(
                        "DROPPED_CONTEXT",
                        source[position : span.start].decode("utf-8"),
                        position,
                        span.start,
                    )
                )
            position = span.end
        if position < len(source):
            entries.append(
                AdapterLossEntry(
                    "DROPPED_CONTEXT", source[position:].decode("utf-8"), position, len(source)
                )
            )
        entries.extend(
            AdapterLossEntry("PRECISION_BOUNDARY", detail)
            for detail in retraction.precision_boundaries
        )
        entries.extend(
            AdapterLossEntry("CONTINUUM_APPROXIMATION", detail)
            for detail in retraction.continuum_approximations
        )

        def unavailable(code: str, detail: str) -> Ok:
            entries.append(AdapterLossEntry("MEASUREMENT_UNAVAILABLE", f"{code}: {detail}"))
            ledger = AdapterLossLedger(
                carrier.prompt_digest,
                carrier.carrier_digest,
                retraction.projection_digest,
                tuple(entries),
            )
            return Ok(
                ProjectionMeasurementV1(
                    ProjectionStatus.NOT_MEASURED,
                    ObstructionMeasurementV1.not_measured(detail, backend="native_projection"),
                    (),
                    (),
                    ledger,
                    refusal_code=code,
                )
            )

        if len(retraction.rates) != len(carrier.network.edges):
            return unavailable(
                "PROJECTION_EDGE_COVERAGE_MISMATCH", "declared edge rates do not cover the carrier"
            )
        native = self._port.measure(carrier, retraction)
        if native.is_err:
            refusal = native.unwrap_err()
            return unavailable(refusal.code, refusal.message)
        evidence = native.unwrap()
        if (
            type(evidence) is not NativeProjectionEvidenceV1
            or len(evidence.projected_cochain) != len(carrier.network.edges)
            or tuple(r.edge_index for r in evidence.normal_residuals)
            != tuple(range(len(carrier.network.edges)))
            or any(
                len(residual.vector) != len(rate)
                for residual, rate in zip(evidence.normal_residuals, retraction.rates, strict=True)
            )
        ):
            return unavailable(
                "PROJECTION_CARRIER_MISMATCH",
                "projection port returned evidence for a different carrier",
            )
        if evidence.input_digest != projection_request_digest(carrier, retraction):
            return unavailable(
                "PROJECTION_INPUT_BINDING_MISMATCH",
                "projection evidence is not bound to this prompt/carrier/retraction request",
            )
        refused = False
        for residual in evidence.normal_residuals:
            entries.append(
                AdapterLossEntry(
                    "NORMAL_RESIDUAL",
                    f"edge={residual.edge_index}; n_e={','.join(canonical_rational(x) for x in residual.vector)}; coordinate_l1={canonical_rational(residual.l1_norm)}",
                )
            )
            if residual.l1_norm > retraction.epsilon_proj:
                refused = True
                entries.append(
                    AdapterLossEntry(
                        "PROJECTION_OBSTRUCTION",
                        f"edge={residual.edge_index}; normal norm {canonical_rational(residual.l1_norm)} exceeds epsilon_proj={canonical_rational(retraction.epsilon_proj)}; explicit carrier expansion or separately licensed lift required",
                    )
                )
        ledger = AdapterLossLedger(
            carrier.prompt_digest,
            carrier.carrier_digest,
            retraction.projection_digest,
            tuple(entries),
        )
        return Ok(
            ProjectionMeasurementV1(
                ProjectionStatus.REFUSED if refused else ProjectionStatus.MEASURED,
                evidence.measurement,
                evidence.normal_residuals,
                evidence.projected_cochain,
                ledger,
                evidence.input_digest,
                "PROJECTION_TOLERANCE_EXCEEDED" if refused else None,
                evidence.native_outcomes_json,
            )
        )
