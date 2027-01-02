"""Versioned values for Woland's concrete mission operations. AuthorityEffect: None."""

from __future__ import annotations

import base64
from hashlib import sha256
from typing import Annotated, Literal

from pydantic import (
    AfterValidator,
    BaseModel,
    ConfigDict,
    Field,
    JsonValue,
    field_serializer,
    model_validator,
)

from omega_engine_pfp.domain.entities.candidate_artifact import CandidateArtifactV1
from omega_engine_pfp.domain.homology.cochain import Cochain
from omega_engine_pfp.domain.shared_kernel.result import TerminalStatus as PfpTerminalStatus
from omega_engine.moscow.operads.domain.pfp_operad.specification import SourceByteSpan, SourceDocument
from omega_engine_pfp.domain.pfp_ingress import strict_json
from omega_engine_pfp.domain.shared_kernel.canonical import canonical_unwire
from omega_engine_woland.domain.evidence import (
    CandidateCheckV1,
    CheckerVerdict,
    MeasurementStatus,
    canonical_rational,
    parse_exact_rational,
)
from omega_engine_woland.domain.native_gate_check import (
    NativePrimaryGateReceipt,
    native_response_semantics,
)
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes

Digest = Annotated[str, Field(pattern=r"^[0-9a-f]{64}$")]
Name = Annotated[str, Field(min_length=1, max_length=256)]


def value_digest(value: object) -> str:
    return sha256(canonical_bytes(value)).hexdigest()


class MissionValue(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid", frozen=True, allow_inf_nan=False)
    authority_effect: Literal["None"] = "None"


class RawPacket(MissionValue):
    schema_version: Literal["omega.woland.raw-packet.v1"] = "omega.woland.raw-packet.v1"
    task_id: Name
    raw_base64: Annotated[str, Field(min_length=1, max_length=87_384)]
    source_sha256: Digest
    payload_schema: dict[str, JsonValue]

    def raw_bytes(self) -> bytes:
        raw = base64.b64decode(self.raw_base64, validate=True)
        if not 1 <= len(raw) <= 65_536 or sha256(raw).hexdigest() != self.source_sha256:
            raise ValueError("RAW_PACKET_SOURCE_MISMATCH")
        return raw

    @model_validator(mode="after")
    def bound_source(self):
        self.raw_bytes()
        return self


class SanitizedPacket(MissionValue):
    """Schema-checked data retaining the raw source; no semantic safety claim."""

    schema_version: Literal["omega.woland.sanitized-packet.v1"] = "omega.woland.sanitized-packet.v1"
    source: RawPacket
    payload: dict[str, JsonValue]
    payload_sha256: Digest
    validation: Literal["SYNTAX_AND_DECLARED_SCHEMA"] = "SYNTAX_AND_DECLARED_SCHEMA"

    @model_validator(mode="after")
    def bound_payload(self):
        if value_digest(self.payload) != self.payload_sha256:
            raise ValueError("SANITIZED_PACKET_PAYLOAD_MISMATCH")
        if canonical_bytes(strict_json(self.source.raw_bytes().decode("utf-8"))) != canonical_bytes(self.payload):
            raise ValueError("SANITIZED_PACKET_SOURCE_MISMATCH")
        return self


class Contract(MissionValue):
    schema_version: Literal["omega.woland.contract.v1"] = "omega.woland.contract.v1"
    task_id: Name
    objective: Annotated[str, Field(min_length=1, max_length=16_384)]
    constraints: Annotated[tuple[Name, ...], Field(max_length=64)] = ()
    acceptance: Annotated[tuple[Name, ...], Field(max_length=64)] = ()
    answer_schema: dict[str, JsonValue]


class Context(MissionValue):
    """Only host-selected public context may be supplied to the proposer."""

    schema_version: Literal["omega.woland.context.v1"] = "omega.woland.context.v1"
    task_id: Name
    attempt_id: Name
    public_data: dict[str, JsonValue]


class CandidateProposal(MissionValue):
    """Structural candidate/capture wire; the adapter replays its current input binding.

    Parsing this value alone neither authenticates a model nor accepts its answer.
    """

    schema_version: Literal["omega.woland.candidate-proposal.v1"] = "omega.woland.candidate-proposal.v1"
    contract: Contract
    context: Context
    artifact: dict[str, JsonValue]
    pfp_record: dict[str, JsonValue]

    def candidate(self) -> CandidateArtifactV1:
        return CandidateArtifactV1.from_dict(self.artifact)

    def payload_bytes(self) -> bytes:
        return canonical_bytes(canonical_unwire(self.artifact["payload"]))

    @model_validator(mode="after")
    def bound_proposal(self):
        artifact = self.candidate()
        if (artifact.packet_id != value_digest(self.contract.model_dump(mode="json"))
            or artifact.producer_id != "begemot" or self.contract.task_id != self.context.task_id):
            raise ValueError("PROPOSAL_CONTRACT_MISMATCH")
        record = self.pfp_record
        raw = base64.b64decode(record["raw_reply_base64"], validate=True)
        if sha256(raw).hexdigest() != record.get("raw_reply_sha256") or len(raw) != record.get("raw_reply_bytes"):
            raise ValueError("PROPOSAL_RAW_MISMATCH")
        envelope = strict_json(raw.decode("utf-8"))
        binding = record.get("binding")
        if (type(envelope) is not dict or type(binding) is not dict
            or set(envelope) != {"task_id", "attempt_id", "input_sha256", "answer"}
            or envelope["task_id"] != self.contract.task_id
            or envelope["attempt_id"] != self.context.attempt_id
            or any(envelope[key] != binding.get(key) for key in ("task_id", "attempt_id", "input_sha256"))
            or record.get("schema_valid") is not True or record.get("evidence_grade") != "UNVERIFIED"
            or record.get("authority_effect") != "None"
            or canonical_bytes(envelope["answer"]) != self.payload_bytes()
            or canonical_bytes(record.get("answer")) != self.payload_bytes()):
            raise ValueError("PROPOSAL_PFP_BINDING_MISMATCH")
        return self


class GroundTruth(MissionValue):
    """Reference to a host-owned checker fixture; contains no answer or capability."""

    schema_version: Literal["omega.woland.ground-truth.v1"] = "omega.woland.ground-truth.v1"
    task_id: Name
    checker_id: Name
    reference_sha256: Digest


class FlawAudit(MissionValue):
    schema_version: Literal["omega.woland.flaw-audit.v1"] = "omega.woland.flaw-audit.v1"
    candidate: CandidateProposal
    ground_truth: GroundTruth
    check: dict[str, JsonValue]

    @model_validator(mode="after")
    def bound_check(self):
        check = self.check
        if set(check) != {"verdict", "candidate_id", "candidate_content_sha256", "checker_id",
            "checker_receipt_sha256", "checker_receipt_hex", "reason"}:
            raise ValueError("CHECKER_WIRE_FIELDS")
        checked = CandidateCheckV1(CheckerVerdict(check["verdict"]), check["candidate_id"],
            check["candidate_content_sha256"], check["checker_id"], check["checker_receipt_sha256"],
            bytes.fromhex(check["checker_receipt_hex"]), check["reason"])
        if (self.candidate.contract.task_id != self.ground_truth.task_id
            or checked.candidate_id != self.candidate.candidate().candidate_id
            or checked.candidate_content_sha256 != "sha256:" + sha256(self.candidate.payload_bytes()).hexdigest()
            or checked.checker_id != self.ground_truth.checker_id):
            raise ValueError("CHECKER_CANDIDATE_MISMATCH")
        if checked.verdict is not CheckerVerdict.NOT_MEASURED:
            receipt = strict_json(checked.checker_receipt_bytes.decode("utf-8"))
            if type(receipt) is not dict or any(receipt.get(key) != check[key] for key in
                ("verdict", "candidate_content_sha256", "checker_id")):
                raise ValueError("CHECKER_RECEIPT_MISMATCH")
            if receipt.get("candidate_id", checked.candidate_id) != checked.candidate_id:
                raise ValueError("CHECKER_RECEIPT_MISMATCH")
        return self


def _rational(text: str) -> str:
    if canonical_rational(parse_exact_rational(text)) != text:
        raise ValueError("CANONICAL_RATIONAL_REQUIRED")
    return text


Rational = Annotated[str, Field(min_length=1, max_length=256), AfterValidator(_rational)]
Vector = Annotated[tuple[Rational, ...], Field(min_length=1, max_length=64)]


class PrimalResidual(MissionValue):
    """Ordered exact problem and candidate residual; optimality is not assumed."""

    schema_version: Literal["omega.woland.primal-residual.v1"] = "omega.woland.primal-residual.v1"
    task_id: Name
    carrier_id: Name
    ordered_vertices: Annotated[tuple[Name, ...], Field(min_length=1, max_length=64)]
    ordered_edges: Annotated[tuple[Name, ...], Field(min_length=1, max_length=64)]
    d0: Annotated[tuple[Vector, ...], Field(min_length=1, max_length=64)]
    omega: Vector
    alpha: Vector
    residual: Vector
    value: Rational
    norm_profile: Literal["l1-unweighted-v1"] = "l1-unweighted-v1"

    @model_validator(mode="after")
    def actual_residual(self):
        n, m = len(self.ordered_vertices), len(self.ordered_edges)
        if (len(set(self.ordered_vertices)) != n or len(set(self.ordered_edges)) != m
            or len(self.d0) != m or any(len(row) != n for row in self.d0)
            or len(self.alpha) != n or len(self.omega) != m or len(self.residual) != m):
            raise ValueError("PRIMAL_DIMENSIONS_OR_BASIS")
        alpha = tuple(map(parse_exact_rational, self.alpha))
        residual = tuple(parse_exact_rational(w) - sum(parse_exact_rational(a) * p
            for a, p in zip(row, alpha, strict=True)) for row, w in zip(self.d0, self.omega, strict=True))
        if (residual != tuple(map(parse_exact_rational, self.residual))
            or sum(map(abs, residual)) != parse_exact_rational(self.value)):
            raise ValueError("PRIMAL_RESIDUAL_MISMATCH")
        return self


class DualMultiplier(MissionValue):
    schema_version: Literal["omega.woland.dual-multiplier.v1"] = "omega.woland.dual-multiplier.v1"
    primal_sha256: Digest
    values: Vector


class DualityReceipt(MissionValue):
    """Exact unweighted wire only; not authentication, Gate06 or global closure.

    The executable adapter calls the existing native verifier. Standalone JSON
    construction is not evidence of that invocation and must be replayed.
    """

    schema_version: Literal["omega.woland.duality-receipt.v1"] = "omega.woland.duality-receipt.v1"
    primal: PrimalResidual
    dual: DualMultiplier
    value: Rational
    native_result: dict[str, JsonValue]
    scope: Literal["EXACT_UNWEIGHTED_L1_CERTIFICATE"] = "EXACT_UNWEIGHTED_L1_CERTIFICATE"

    @model_validator(mode="after")
    def bound_certificate(self):
        primal, dual = self.primal, self.dual
        if (dual.primal_sha256 != value_digest(primal.model_dump(mode="json"))
            or len(dual.values) != len(primal.omega) or self.value != primal.value):
            raise ValueError("DUAL_PROBLEM_BINDING_MISMATCH")
        y = tuple(map(parse_exact_rational, dual.values))
        if any(abs(v) > 1 for v in y) or any(sum(parse_exact_rational(row[j]) * v
            for row, v in zip(primal.d0, y, strict=True)) != 0 for j in range(len(primal.alpha))):
            raise ValueError("DUAL_INFEASIBLE")
        if sum(parse_exact_rational(w) * v for w, v in zip(primal.omega, y, strict=True)) != parse_exact_rational(self.value):
            raise ValueError("DUALITY_GAP")
        native = self.native_result
        result = native.get("result")
        if (native.get("success") is not True or native.get("action") != "verify_l1_certificate"
            or type(result) is not dict or result.get("accepted") is not True):
            raise ValueError("EXACT_CERTIFICATE_NOT_ACCEPTED")
        cert = result.get("certificate", {})
        if (cert.get("dual_value") != self.value or cert.get("residual", {}).get("l1") != self.value
            or cert.get("residual", {}).get("vector") != list(primal.residual)):
            raise ValueError("EXACT_CERTIFICATE_RESULT_MISMATCH")
        return self


def _checked_wire(model, value):
    """Reparse nested wires too; a constructed model is not a checked operand."""
    raw = value.model_dump(mode="python", by_alias=True, exclude_unset=True) if isinstance(value, BaseModel) else value
    return model.model_validate_json(canonical_bytes(raw))


class RawSpan(MissionValue):
    """A retained PFP source and its byte-exact span, without text normalization."""

    schema_version: Literal["omega.woland.raw-span.v1"] = "omega.woland.raw-span.v1"
    source: SourceDocument
    span: SourceByteSpan

    def span_bytes(self) -> bytes:
        source = _checked_wire(SourceDocument, self.source)
        span = _checked_wire(SourceByteSpan, self.span)
        raw = source.content_utf8.encode("utf-8")
        if (span.source_id != source.source_id or span.source_sha256 != sha256(raw).hexdigest()
                or span.end_byte > len(raw)):
            raise ValueError("RAW_SPAN_SOURCE_BINDING_MISMATCH")
        raw[:span.start_byte].decode("utf-8")
        raw[:span.end_byte].decode("utf-8")
        selected = raw[span.start_byte:span.end_byte]
        selected.decode("utf-8")
        if sha256(selected).hexdigest() != span.span_sha256:
            raise ValueError("RAW_SPAN_CONTENT_MISMATCH")
        return selected

    @model_validator(mode="after")
    def bound_span(self):
        self.span_bytes()
        return self


class GateWitness(MissionValue):
    """Existing captured gate wire with checked request/stream bindings.

    The host must still select/replay its pinned binary. These captured values
    neither authenticate a process nor admit or authorize an operation.
    """

    schema_version: Literal["omega.woland.gate-witness.v1"] = "omega.woland.gate-witness.v1"
    request: dict[str, JsonValue]
    response: dict[str, JsonValue]
    process: dict[str, JsonValue]
    binary: dict[str, JsonValue]
    receipt: NativePrimaryGateReceipt

    @field_serializer("receipt")
    def native_receipt_wire(self, receipt):
        return receipt.model_dump(mode="python", by_alias=True, exclude_unset=True)

    @model_validator(mode="after")
    def bound_gate_capture(self):
        receipt = _checked_wire(NativePrimaryGateReceipt, self.receipt)
        try:
            if (set(self.binary) != {"path", "sha256"}
                    or type(self.binary["path"]) is not str or not self.binary["path"].strip()
                    or type(self.binary["sha256"]) is not str or len(self.binary["sha256"]) != 64
                    or not set(self.binary["sha256"]) <= set("0123456789abcdef")):
                raise ValueError("GATE_WITNESS_BINARY_BINDING_REQUIRED")
            if (self.request.get("operation") != "gate_evaluate"
                    or self.request.get("gate_id") != receipt.gate_id
                    or self.response.get("success") is not True
                    or self.response["result"].get("refusal") is not None):
                raise ValueError("GATE_WITNESS_RECEIPT_REQUIRED")
            native_response_semantics(self.process, self.request, self.response, self.binary)
            expected = receipt.model_dump(mode="json", by_alias=True, exclude_unset=True)
            if canonical_bytes(expected) != canonical_bytes(self.response["result"]["outcome"]):
                raise ValueError("GATE_WITNESS_RECEIPT_MISMATCH")
        except (KeyError, TypeError, AttributeError) as exc:
            raise ValueError("GATE_WITNESS_CAPTURE_INVALID") from exc
        return self


class CochainDefect(MissionValue):
    """The existing ordered exact residual, not an optimality or closure proof."""

    schema_version: Literal["omega.woland.cochain-defect.v1"] = "omega.woland.cochain-defect.v1"
    primal: PrimalResidual
    primal_sha256: Digest
    scope: Literal["ORDERED_UNWEIGHTED_L1_RESIDUAL"] = "ORDERED_UNWEIGHTED_L1_RESIDUAL"

    def checked_primal(self) -> PrimalResidual:
        primal = _checked_wire(PrimalResidual, self.primal)
        if self.primal_sha256 != value_digest(primal.model_dump(mode="json")):
            raise ValueError("COCHAIN_DEFECT_PROBLEM_BINDING_MISMATCH")
        return primal

    def as_cochain(self) -> Cochain:
        """Exact degree-one values; the enclosing wire retains the ordered basis."""
        primal = self.checked_primal()
        return Cochain(dimension=1, values=tuple(map(parse_exact_rational, primal.residual)))

    @model_validator(mode="after")
    def bound_residual(self):
        self.checked_primal()
        return self


class TerminalStatus(MissionValue):
    """Four scoped PFP terminals; this is not a universal task-status algebra.

    A successful finite candidate check with no defect observation leaves the
    residual NOT_MEASURED. It does not assert zero residual or global closure.
    An observed defect must be identified in the same candidate's checker
    receipt, not merely have the same task label.
    """

    schema_version: Literal["omega.woland.terminal-status.v1"] = "omega.woland.terminal-status.v1"
    status: Literal[PfpTerminalStatus.VERIFIED, PfpTerminalStatus.VERIFIED_WITH_RESIDUALS,
                    PfpTerminalStatus.REFUSED, PfpTerminalStatus.NEEDS_EXTERNAL_ORACLE]
    audit: FlawAudit
    defect: CochainDefect | None = None
    residual_measurement: MeasurementStatus
    scope: Literal["BOUND_CANDIDATE_CHECK"] = "BOUND_CANDIDATE_CHECK"

    @staticmethod
    def _status_for(audit: FlawAudit, defect: CochainDefect | None) -> PfpTerminalStatus:
        verdict = CheckerVerdict(audit.check["verdict"])
        if verdict is CheckerVerdict.NOT_MEASURED:
            return PfpTerminalStatus.NEEDS_EXTERNAL_ORACLE
        if verdict is CheckerVerdict.REJECTED:
            return PfpTerminalStatus.REFUSED
        if defect is not None and parse_exact_rational(defect.checked_primal().value) != 0:
            return PfpTerminalStatus.VERIFIED_WITH_RESIDUALS
        return PfpTerminalStatus.VERIFIED

    @classmethod
    def from_audit(cls, audit: FlawAudit, defect: CochainDefect | None = None):
        checked = _checked_wire(FlawAudit, audit)
        observed = None if defect is None else _checked_wire(CochainDefect, defect)
        return cls(status=cls._status_for(checked, observed), audit=checked, defect=observed,
                   residual_measurement=MeasurementStatus.NOT_MEASURED if observed is None else MeasurementStatus.MEASURED)

    @model_validator(mode="after")
    def bound_terminal(self):
        audit = _checked_wire(FlawAudit, self.audit)
        defect = None if self.defect is None else _checked_wire(CochainDefect, self.defect)
        if defect is not None and defect.primal.task_id != audit.candidate.contract.task_id:
            raise ValueError("TERMINAL_DEFECT_TASK_MISMATCH")
        if defect is not None:
            try:
                receipt = strict_json(bytes.fromhex(audit.check["checker_receipt_hex"]).decode("utf-8"))
            except (ValueError, TypeError, KeyError) as exc:
                raise ValueError("TERMINAL_DEFECT_CANDIDATE_BINDING_MISMATCH") from exc
            if type(receipt) is not dict or receipt.get("primal_sha256") != defect.primal_sha256:
                raise ValueError("TERMINAL_DEFECT_CANDIDATE_BINDING_MISMATCH")
        expected_measurement = MeasurementStatus.NOT_MEASURED if defect is None else MeasurementStatus.MEASURED
        if self.status != self._status_for(audit, defect) or self.residual_measurement is not expected_measurement:
            raise ValueError("TERMINAL_EVIDENCE_MISMATCH")
        return self
