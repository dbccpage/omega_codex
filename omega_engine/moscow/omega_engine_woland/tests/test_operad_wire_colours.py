"""Concrete wire colours retain existing source, gate and exact evidence owners."""

import base64
import copy
import json
import os
import tempfile
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.domain.shared_kernel.result import TerminalStatus as PfpTerminalStatus
from omega_engine.moscow.operads.domain.pfp_operad.specification import SourceByteSpan, SourceDocument
from omega_engine_woland.domain.evidence import CandidateCheckV1, CheckerVerdict, MeasurementStatus
from omega_engine_woland.infrastructure.operad_contracts import (
    CochainDefect,
    Context,
    Contract,
    FlawAudit,
    GateWitness,
    GroundTruth,
    PrimalResidual,
    RawSpan,
    TerminalStatus,
    value_digest,
)
from omega_engine_woland.infrastructure.teamwork_native_gates import (
    _host,
    _invoke,
    bind_native_gate_check,
)
from omega_engine_woland.infrastructure.typed_operad import TypedWolandOperad


def raw_span(text="aé🙂z", start=1, end=7):
    raw = text.encode("utf-8")
    return RawSpan(
        source=SourceDocument(source_id="seed", artifact_id="source", content_utf8=text),
        span=SourceByteSpan(span_id="selected", source_id="seed", source_sha256=sha256(raw).hexdigest(),
            start_byte=start, end_byte=end, span_sha256=sha256(raw[start:end]).hexdigest(), colour="RawSpan"),
    )


def test_raw_span_retains_unicode_bytes_and_reuses_the_existing_digest_span():
    selected = raw_span()
    assert type(selected.span) is SourceByteSpan
    assert selected.span_bytes() == "é🙂".encode()
    assert selected.source.content_utf8 == "aé🙂z"
    assert RawSpan.model_validate_json(selected.model_dump_json()) == selected
    assert selected.authority_effect == "None"


@pytest.mark.parametrize("mutation", [
    {"source": {"content_utf8": "different"}},
    {"span": {"source_id": "foreign"}},
    {"span": {"source_sha256": "0" * 64}},
    {"span": {"span_sha256": "0" * 64}},
    {"span": {"start_byte": 2}},
    {"span": {"end_byte": 6}},
    {"span": {"end_byte": 99}},
    {"span": {"start_byte": True}},
    {"span": {"start_byte": 2, "end_byte": 2}},
])
def test_raw_span_refuses_changed_sources_digests_and_invalid_utf8_boundaries(mutation):
    data = raw_span().model_dump(mode="json")
    for field, updates in mutation.items():
        data[field].update(updates)
    if "span" in mutation and {"start_byte", "end_byte"} & mutation["span"].keys():
        raw = data["source"]["content_utf8"].encode()
        data["span"]["span_sha256"] = sha256(raw[data["span"]["start_byte"]:data["span"]["end_byte"]]).hexdigest()
    with pytest.raises(ValueError):
        RawSpan.model_validate_json(json.dumps(data))


@pytest.fixture(scope="module")
def native_witnesses(tmp_path_factory):
    binary = Path(os.environ["OMEGA_SYMBOL_GAME_HOST"])
    host, identity, captures = _host(bind_native_gate_check(binary_path=binary))
    original = tempfile.tempdir
    tempfile.tempdir = str(tmp_path_factory.mktemp("wire-native"))
    rows = {}
    clean = {"pipeline_stage": 1, "prior_stage_status": "PASS", "has_mock_injection": False,
             "skipped_checks": [], "suppressed_errors": []}
    try:
        for name, payload in (("pass", clean), ("hold", {}),
                              ("refuse", {**clean, "has_mock_injection": True})):
            request = {"operation": "gate_evaluate", "gate_id": "PFP-12-PILATE",
                       "payload": payload, "history_edges": []}
            response = _invoke(host, request)
            rows[name] = {"request": request, "response": response, "process": captures[-1],
                          "binary": identity, "receipt": response["result"]["outcome"]}
        return rows
    finally:
        tempfile.tempdir = original


def test_gate_witness_reuses_actual_native_receipts_without_conferring_admission(native_witnesses):
    statuses = []
    for data in native_witnesses.values():
        witness = GateWitness.model_validate_json(json.dumps(data))
        statuses.append(witness.receipt.status)
        assert witness.receipt.model_dump(mode="json", by_alias=True, exclude_unset=True) == data["receipt"]
        assert witness.receipt.can_authorize is False
        assert witness.authority_effect == "None"
    assert statuses == ["PASS", "HOLD", "REFUSE"]


def test_gate_witness_round_trip_keeps_the_native_schema_alias(native_witnesses):
    from omega_engine_woland.infrastructure.typed_operad import validate_wire_colour

    witness = GateWitness.model_validate_json(json.dumps(native_witnesses["pass"]))
    stored = witness.model_dump(mode="json")
    assert stored["receipt"]["schema"] == "woland.pfp.gate-receipt.v1"
    assert "wire_schema" not in stored["receipt"]
    assert validate_wire_colour("GateWitness", witness) == witness


@pytest.mark.parametrize("change", ["request", "receipt", "raw", "rehashed_outcome"])
def test_gate_witness_rejects_detached_or_rehashed_wrong_request_evidence(native_witnesses, change):
    data = copy.deepcopy(native_witnesses["pass"])
    if change == "request":
        data["request"]["payload"]["has_mock_injection"] = True
    elif change == "receipt":
        data["receipt"]["input_sha256"] = "sha256:" + "0" * 64
    elif change == "raw":
        data["process"]["stdout_base64"] = base64.b64encode(b"{}").decode()
    else:
        data["response"]["result"]["outcome"]["input_sha256"] = "sha256:" + "0" * 64
        data["receipt"] = copy.deepcopy(data["response"]["result"]["outcome"])
        raw = json.dumps(data["response"]).encode()
        data["process"]["stdout_base64"] = base64.b64encode(raw).decode()
        data["process"]["stdout_sha256"] = sha256(raw).hexdigest()
    with pytest.raises(ValueError):
        GateWitness.model_validate_json(json.dumps(data))


def defect(*, task_id="example", zero=False):
    primal = PrimalResidual(task_id=task_id, carrier_id="ordered-two-edge-v1",
        ordered_vertices=("v",), ordered_edges=("first", "second"), d0=(("1",), ("1",)),
        omega=("0", "0") if zero else ("1/2", "-1/3"), alpha=("0",),
        residual=("0", "0") if zero else ("1/2", "-1/3"), value="0" if zero else "5/6")
    return CochainDefect(primal=primal, primal_sha256=value_digest(primal.model_dump(mode="json")))


def test_cochain_defect_retains_exact_signed_residual_and_the_ordered_problem():
    measured = defect()
    cochain = measured.as_cochain()
    assert cochain.dimension == 1
    assert cochain.values == (Fraction(1, 2), Fraction(-1, 3))
    assert measured.primal.value == "5/6"
    assert measured.primal.ordered_edges == ("first", "second")
    assert measured.scope == "ORDERED_UNWEIGHTED_L1_RESIDUAL"


def test_new_wrappers_revalidate_constructed_nested_models():
    selected = raw_span()
    forged_span = selected.span.model_copy(update={"start_byte": True})
    with pytest.raises(ValueError):
        RawSpan(source=selected.source, span=forged_span)
    measured = defect()
    forged_primal = measured.primal.model_copy(update={"residual": ("0", "0"), "value": "0"})
    with pytest.raises(ValueError):
        CochainDefect(primal=forged_primal, primal_sha256=value_digest(forged_primal.model_dump(mode="json")))


@pytest.mark.parametrize("field,value", [
    ("residual", ["0", "0"]), ("value", "0"), ("omega", [0.5, "-1/3"]),
    ("ordered_edges", ["second", "first"]), ("d0", [["2"], ["1"]]),
])
def test_cochain_defect_refuses_forged_residual_float_or_changed_problem(field, value):
    data = defect().model_dump(mode="json")
    data["primal"][field] = value
    with pytest.raises(ValueError):
        CochainDefect.model_validate_json(json.dumps(data))


class FixtureReply:
    def generate_candidate(self, prompt):
        fields = prompt.response_schema["properties"]
        return json.dumps({key: fields[key]["const"] for key in
            ("task_id", "attempt_id", "input_sha256")} | {"answer": 4})


class FixtureCheck:
    def __init__(self, verdict, primal_sha256=None):
        self.verdict, self.primal_sha256 = verdict, primal_sha256

    def check_candidate(self, **kwargs):
        digest = "sha256:" + sha256(kwargs["candidate_bytes"]).hexdigest()
        if self.verdict is CheckerVerdict.NOT_MEASURED:
            return Ok(CandidateCheckV1(self.verdict, kwargs["candidate_id"], digest,
                "fixture-v1", reason="The fixture checker is unavailable"))
        receipt = {"candidate_id": kwargs["candidate_id"], "candidate_content_sha256": digest,
                   "checker_id": "fixture-v1", "verdict": self.verdict.value}
        if self.primal_sha256 is not None:
            receipt["primal_sha256"] = self.primal_sha256
        raw = json.dumps(receipt).encode()
        return Ok(CandidateCheckV1(self.verdict, kwargs["candidate_id"], digest, "fixture-v1",
            "sha256:" + sha256(raw).hexdigest(), raw, "Finite test-only checker capture"))


@pytest.fixture(scope="module")
def audits():
    contract = Contract(task_id="example", objective="Return the supplied integer",
                        answer_schema={"type": "integer"})
    context = Context(task_id="example", attempt_id="fixture-attempt", public_data={"value": 4})
    truth = GroundTruth(task_id="example", checker_id="fixture-v1", reference_sha256="a" * 64)
    rows = {}
    cases = [(verdict, verdict, defect().primal_sha256 if verdict is CheckerVerdict.ACCEPTED else None)
             for verdict in CheckerVerdict]
    cases += [("accepted-zero", CheckerVerdict.ACCEPTED, defect(zero=True).primal_sha256),
              ("accepted-unbound", CheckerVerdict.ACCEPTED, None)]
    for key, verdict, primal_sha256 in cases:
        runner = TypedWolandOperad(native_host=RustSymbolGameHost(), provider=FixtureReply(),
                                  candidate_checker=FixtureCheck(verdict, primal_sha256), ground_truth=truth)
        proposal = runner.execute("woland.begemot.propose.v1", [contract, context])
        assert proposal.refusal is None
        checked = runner.execute("woland.koroviev.audit.v1", [proposal.output, truth])
        assert checked.refusal is None
        rows[key] = FlawAudit.model_validate_json(json.dumps(checked.output))
    return rows


def test_terminal_status_uses_existing_verdicts_and_preserves_unobserved_residual(audits):
    accepted = TerminalStatus.from_audit(audits[CheckerVerdict.ACCEPTED])
    assert accepted.status is PfpTerminalStatus.VERIFIED
    assert accepted.residual_measurement is MeasurementStatus.NOT_MEASURED
    assert accepted.defect is None
    assert accepted.scope == "BOUND_CANDIDATE_CHECK"
    assert TerminalStatus.from_audit(audits[CheckerVerdict.REJECTED]).status is PfpTerminalStatus.REFUSED
    assert TerminalStatus.from_audit(audits[CheckerVerdict.NOT_MEASURED]).status is PfpTerminalStatus.NEEDS_EXTERNAL_ORACLE
    residual = TerminalStatus.from_audit(audits[CheckerVerdict.ACCEPTED], defect())
    assert residual.status is PfpTerminalStatus.VERIFIED_WITH_RESIDUALS
    assert residual.residual_measurement is MeasurementStatus.MEASURED
    zero = TerminalStatus.from_audit(audits["accepted-zero"], defect(zero=True))
    assert zero.status is PfpTerminalStatus.VERIFIED
    assert zero.residual_measurement is MeasurementStatus.MEASURED
    assert all(item.authority_effect == "None" for item in (accepted, residual, zero))


@pytest.mark.parametrize("change", ["promoted_unavailable", "erased_residual", "fake_measurement", "foreign_task"])
def test_terminal_status_rejects_unsupported_promotion_or_detached_evidence(audits, change):
    source = TerminalStatus.from_audit(audits[CheckerVerdict.ACCEPTED], defect()).model_dump(mode="json")
    if change == "promoted_unavailable":
        source["audit"] = audits[CheckerVerdict.NOT_MEASURED].model_dump(mode="json")
    elif change == "erased_residual":
        source["status"] = "Verified"
    elif change == "fake_measurement":
        source["residual_measurement"] = "NOT_MEASURED"
    else:
        source["defect"] = defect(task_id="foreign").model_dump(mode="json")
    with pytest.raises(ValueError):
        TerminalStatus.model_validate_json(json.dumps(source))


def test_terminal_factory_rechecks_constructed_audit_instead_of_trusting_its_verdict(audits):
    audit = audits[CheckerVerdict.NOT_MEASURED]
    forged = audit.model_copy(update={"check": {**audit.check, "verdict": "ACCEPTED"}})
    with pytest.raises(ValueError):
        TerminalStatus.from_audit(forged)


def test_same_task_does_not_bind_another_ordered_defect_to_the_checked_candidate(audits):
    data = defect().model_dump(mode="json")
    data["primal"]["ordered_edges"] = ["second", "first"]
    data["primal_sha256"] = value_digest(data["primal"])
    substituted = CochainDefect.model_validate_json(json.dumps(data))
    with pytest.raises(ValueError, match="TERMINAL_DEFECT_CANDIDATE_BINDING_MISMATCH"):
        TerminalStatus.from_audit(audits[CheckerVerdict.ACCEPTED], substituted)


def test_a_checker_receipt_without_the_defect_identity_cannot_observe_residual(audits):
    unbound = audits["accepted-unbound"]
    assert TerminalStatus.from_audit(unbound).residual_measurement is MeasurementStatus.NOT_MEASURED
    with pytest.raises(ValueError, match="TERMINAL_DEFECT_CANDIDATE_BINDING_MISMATCH"):
        TerminalStatus.from_audit(unbound, defect())


def test_new_wire_colour_ports_bind_distinct_models_without_changing_the_coarse_catalog():
    from omega_engine_woland.infrastructure.typed_operad import wire_colour_ports
    from omega_engine.moscow.operads.domain.ddc_execution.constants import (
        ADMITTED_FINITE_COLOURS,
    )

    ports = wire_colour_ports()
    models = {"RawSpan": RawSpan, "GateWitness": GateWitness,
              "CochainDefect": CochainDefect, "TerminalStatus": TerminalStatus}
    assert set(models) <= ports.keys()
    assert len({str(ports[name].schema_digest) for name in models}) == 4
    for name, model in models.items():
        port = ports[name]
        assert str(port.colour_id) in ADMITTED_FINITE_COLOURS
        assert str(port.schema_digest) == "sha256:" + value_digest(model.model_json_schema())
        assert port.validator_ref == "omega_engine_woland.infrastructure.operad_contracts::" + name
        from omega_engine_woland.infrastructure import operad_contracts
        assert str(port.validator_digest) == "sha256:" + sha256(Path(operad_contracts.__file__).read_bytes()).hexdigest()


def test_registered_interpretations_execute_their_actual_bound_validators(native_witnesses, audits):
    from omega_engine_woland.infrastructure.typed_operad import validate_wire_colour

    values = {"RawSpan": raw_span(),
              "GateWitness": GateWitness.model_validate_json(json.dumps(native_witnesses["pass"])),
              "CochainDefect": defect(),
              "TerminalStatus": TerminalStatus.from_audit(audits[CheckerVerdict.ACCEPTED])}
    for name, value in values.items():
        assert validate_wire_colour(name, value) == value
    forged = raw_span().model_copy(update={"span": raw_span().span.model_copy(update={"start_byte": True})})
    with pytest.raises(ValueError):
        validate_wire_colour("RawSpan", forged)
