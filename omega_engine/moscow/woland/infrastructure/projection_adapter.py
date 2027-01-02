"""Native projection action adapter through the existing OEOS process seam.

Retains and replays complete input-bound runtime outcomes. Python neither
constructs coboundary matrices nor evaluates a mathematical functional.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from collections.abc import Mapping
from fractions import Fraction
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result
from omega_engine_operating_system.adapters.rust_host.ffi import projection_input_digest
from omega_engine_operating_system.adapters.rust_host.theory_requests import exact_wire
from omega_engine_pfp.ffi import RustSymbolGameHost
from omega_engine_woland.domain.evidence import (
    MeasurementStatus,
    ObstructionMeasurementV1,
    parse_exact_rational,
)
from omega_engine_woland.domain.network import Network
from omega_engine_woland.domain.projection import (
    HumanProblemCarrier,
    NativeProjectionEvidenceV1,
    NormalResidual,
    ProjectionMeasurementV1,
    ProjectionRetraction,
    projection_request,
    projection_request_digest,
)


class NativeProjectionAdapter:
    def __init__(self, host: RustSymbolGameHost | None = None) -> None:
        self._host = host

    @staticmethod
    def payload(carrier: HumanProblemCarrier, retraction: ProjectionRetraction) -> dict[str, Any]:
        return projection_request(carrier, retraction)

    @staticmethod
    def _refuse(code: str, message: str) -> Err:
        return Err(
            Refusal(
                code=code,
                message=message,
                locus="omega_engine_woland.infrastructure.projection_adapter",
            )
        )

    def measure(
        self, carrier: HumanProblemCarrier, retraction: ProjectionRetraction
    ) -> Result[NativeProjectionEvidenceV1, Refusal]:
        if type(carrier) is not HumanProblemCarrier or type(retraction) is not ProjectionRetraction:
            return self._refuse(
                "PROJECTION_DOMAIN_TYPE_INVALID", "exact carrier and retraction types required"
            )
        try:
            host = self._host or RustSymbolGameHost()
        except (FileNotFoundError, RuntimeError) as exc:
            return self._refuse("PROJECTION_HOST_UNAVAILABLE", str(exc))
        request = self.payload(carrier, retraction)
        outcome = host.invoke_runtime("projection_evaluate", request)
        if outcome.is_err:
            return outcome
        record = outcome.unwrap()
        if not isinstance(record, Mapping):
            return self._refuse("PROJECTION_PAYLOAD_INVALID", "native outcome must be a mapping")
        if record.get("success") is not True:
            detail = str(record.get("error", "native projection refused"))
            return self._refuse(detail.split(":", 1)[0], detail)
        try:
            receipt = record["result"]
            expected = projection_input_digest(request)
            if (
                receipt["schema_version"] != "omega.symbol-game.projection-receipt.v1"
                or receipt["input_digest"] != expected
                or receipt["authority_effect"] != "None"
            ):
                return self._refuse(
                    "PROJECTION_INPUT_BINDING_MISMATCH",
                    "projection receipt is not bound to this declaration",
                )
            replay = host.invoke_runtime(
                "projection_verify", {"request": request, "receipt": receipt}
            )
            if replay.is_err:
                return replay
            replay_record = replay.unwrap()
            if (
                replay_record.get("success") is not True
                or replay_record["result"].get("accepted") is not True
                or replay_record["result"].get("input_digest") != expected
            ):
                return self._refuse(
                    "PROJECTION_REPLAY_REJECTED",
                    "native replay did not reproduce the complete projection receipt",
                )

            def q(text: str) -> Fraction:
                return Fraction(exact_wire(text))

            residuals = tuple(
                NormalResidual(
                    item["edge_index"], tuple(q(x) for x in item["vector"]), q(item["l1_norm"])
                )
                for item in receipt["normal_residuals"]
            )
            cochain = tuple(q(x) for x in receipt["projected_cochain"])
            if tuple(r.edge_index for r in residuals) != tuple(
                range(len(carrier.network.edges))
            ) or len(cochain) != len(carrier.network.edges):
                return self._refuse(
                    "PROJECTION_CARRIER_MISMATCH", "native evidence has a different edge basis"
                )
            if any(
                len(residual.vector) != len(rate)
                for residual, rate in zip(residuals, retraction.rates, strict=True)
            ):
                return self._refuse(
                    "PROJECTION_CARRIER_MISMATCH",
                    "native residual has a different exact rate space",
                )
            functional = receipt["functional_receipt"]
            if (
                functional["schema_version"] != "omega.symbol-game.functional-receipt.v1"
                or functional["evidence_provenance"] != "VerifierProduced"
                or functional["second_stage_repairs"] != "none"
                or functional["authority_effect"] != "None"
            ):
                return self._refuse(
                    "PROJECTION_FUNCTIONAL_UNVERIFIED",
                    "native functionals lack the declared verifier provenance",
                )
            primal = tuple(q(x) for x in functional["primal_residual"])
            dual = tuple(q(x) for x in functional["dual_witness"])
            if len(primal) != len(cochain) or len(dual) != len(cochain):
                return self._refuse(
                    "PROJECTION_FUNCTIONAL_SHAPE_INVALID",
                    "functional witnesses have another edge basis",
                )
            edge_labels = tuple(f"{u}->{v}" for u, v in carrier.network.edges)
            active = tuple(
                label for label, value in zip(edge_labels, primal, strict=True) if value != 0
            )
            measured = ObstructionMeasurementV1(
                MeasurementStatus.MEASURED,
                "rust_exact_declared_projection",
                q(functional["phi1"]),
                q(functional["gamma2"]),
                len(active),
                active,
                True,
                tuple(zip(edge_labels, dual, strict=True)),
            )
            outcomes = tuple(
                json.dumps(item, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
                for item in (record, replay_record)
            )
            return Ok(
                NativeProjectionEvidenceV1(
                    measured, residuals, cochain, "sha256:" + expected, outcomes
                )
            )
        except (KeyError, TypeError, ValueError, AttributeError) as exc:
            return self._refuse("PROJECTION_PAYLOAD_INVALID", str(exc))


class ProjectionCochainScoringAdapter:
    """Reuse native evidence only for its original, admissible carrier/cochain.

    A different candidate cochain or lifted network requires fresh measurement.
    The loss ledger and complete projection receipt remain with the caller.
    """

    def __init__(
        self,
        carrier: HumanProblemCarrier,
        retraction: ProjectionRetraction,
        receipt: ProjectionMeasurementV1,
        host: RustSymbolGameHost | None = None,
    ) -> None:
        if (
            type(carrier) is not HumanProblemCarrier
            or type(retraction) is not ProjectionRetraction
            or type(receipt) is not ProjectionMeasurementV1
        ):
            raise TypeError("scoring requires exact carrier, retraction and receipt types")
        ledger = receipt.loss_ledger
        if (ledger.prompt_digest, ledger.carrier_digest, ledger.projection_digest) != (
            carrier.prompt_digest,
            carrier.carrier_digest,
            retraction.projection_digest,
        ):
            raise ValueError(
                "PROJECTION_SOURCE_BINDING_MISMATCH: receipt belongs to another declaration"
            )
        expected = projection_request_digest(carrier, retraction)
        if receipt.input_digest is not None and receipt.input_digest != expected:
            raise ValueError(
                "PROJECTION_INPUT_BINDING_MISMATCH: receipt belongs to another native request"
            )
        self._carrier = carrier
        self._retraction = retraction
        self._receipt = receipt
        self._host = host

    def identify_obstructions(
        self,
        carrier_network: Network,
        initial_cochain: Mapping[tuple[Any, Any], Any],
        *,
        ablation_flags: Mapping[str, bool] | None = None,
    ) -> Result[ObstructionMeasurementV1, Refusal]:
        def unmeasured(code: str) -> Ok:
            return Ok(
                ObstructionMeasurementV1.not_measured(
                    code, backend="native_projection_bound_scorer"
                )
            )

        if not self._receipt.is_admissible:
            return unmeasured(self._receipt.refusal_code or "PROJECTION_NOT_MEASURED")
        if type(carrier_network) is not Network or carrier_network != self._carrier.network:
            return unmeasured(
                "PROJECTION_CARRIER_MISMATCH: changed/lifted carrier requires fresh measurement"
            )
        if ablation_flags and (
            set(ablation_flags) != {"no_gauge_change"}
            or ablation_flags["no_gauge_change"] is not True
        ):
            return unmeasured(
                "PROJECTION_ABLATION_UNLICENSED: altered scoring requires fresh measurement"
            )
        try:
            if not isinstance(initial_cochain, Mapping) or set(initial_cochain) != set(
                carrier_network.edges
            ):
                return unmeasured(
                    "PROJECTION_COCHAIN_BASIS_MISMATCH: no omitted or added edge values"
                )
            values = tuple(
                parse_exact_rational(initial_cochain[edge]) for edge in carrier_network.edges
            )
        except (TypeError, ValueError):
            return unmeasured("PROJECTION_COCHAIN_NOT_EXACT")
        if values != self._receipt.projected_cochain:
            return unmeasured(
                "PROJECTION_COCHAIN_MISMATCH: changed candidate requires fresh measurement"
            )
        # A public value object is a claim. Reproduce the complete persisted
        # native receipt before reusing it as gate evidence, even when its
        # input digest is correct and its caller supplied zero-valued fields.
        if len(self._receipt.native_outcomes_json) != 2:
            return unmeasured("PROJECTION_NATIVE_RECEIPT_MISSING")
        try:
            original = json.loads(self._receipt.native_outcomes_json[0])
            prior_replay = json.loads(self._receipt.native_outcomes_json[1])
            if (
                original.get("action") != "projection_evaluate"
                or original.get("success") is not True
                or prior_replay.get("action") != "projection_verify"
                or prior_replay.get("success") is not True
                or prior_replay.get("result", {}).get("accepted") is not True
            ):
                return unmeasured("PROJECTION_NATIVE_OUTCOME_INVALID")
            native = original["result"]
            request = projection_request(self._carrier, self._retraction)
            expected = projection_input_digest(request)
            if native.get("input_digest") != expected:
                return unmeasured("PROJECTION_INPUT_BINDING_MISMATCH")
            host = self._host or RustSymbolGameHost()
            verified = host.invoke_runtime(
                "projection_verify", {"request": request, "receipt": native}
            )
            if verified.is_err:
                return unmeasured(f"PROJECTION_REPLAY_UNAVAILABLE: {verified.unwrap_err().code}")
            replay = verified.unwrap()
            if (
                replay.get("success") is not True
                or replay["result"].get("accepted") is not True
                or replay["result"].get("input_digest") != expected
            ):
                return unmeasured("PROJECTION_REPLAY_REJECTED")

            def q(text: str) -> Fraction:
                return Fraction(exact_wire(text))

            normal = tuple(
                NormalResidual(
                    item["edge_index"], tuple(q(x) for x in item["vector"]), q(item["l1_norm"])
                )
                for item in native["normal_residuals"]
            )
            cochain = tuple(q(x) for x in native["projected_cochain"])
            functional = native["functional_receipt"]
            labels = tuple(f"{u}->{v}" for u, v in carrier_network.edges)
            primal = tuple(q(x) for x in functional["primal_residual"])
            dual = tuple(q(x) for x in functional["dual_witness"])
            active = tuple(label for label, value in zip(labels, primal, strict=True) if value != 0)
            measured = ObstructionMeasurementV1(
                MeasurementStatus.MEASURED,
                "rust_exact_declared_projection",
                q(functional["phi1"]),
                q(functional["gamma2"]),
                len(active),
                active,
                True,
                tuple(zip(labels, dual, strict=True)),
            )
            if (
                self._receipt.measurement != measured
                or self._receipt.normal_residuals != normal
                or self._receipt.projected_cochain != cochain
            ):
                return unmeasured("PROJECTION_RECEIPT_FIELDS_MISMATCH")
            if any(residual.l1_norm > self._retraction.epsilon_proj for residual in normal):
                return unmeasured("PROJECTION_TOLERANCE_EXCEEDED")
            return Ok(measured)
        except FileNotFoundError:
            return unmeasured("PROJECTION_REPLAY_UNAVAILABLE: native host is missing")
        except (KeyError, TypeError, ValueError, AttributeError, RuntimeError) as exc:
            return unmeasured(f"PROJECTION_REPLAY_INVALID: {exc}")
