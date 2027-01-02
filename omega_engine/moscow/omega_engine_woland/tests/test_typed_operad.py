"""Mission operations execute existing native/PFP/checker boundaries."""

import base64
import json
from hashlib import sha256

import pytest

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_woland.infrastructure.operad_contracts import (
    CandidateProposal,
    Context,
    Contract,
    DualMultiplier,
    GroundTruth,
    PrimalResidual,
    RawPacket,
    value_digest,
)
from omega_engine_woland.infrastructure.typed_operad import TypedWolandOperad


def packet(raw=b'{"task":"retain exactly"}'):
    return RawPacket(task_id="task", raw_base64=base64.b64encode(raw).decode(),
        source_sha256=sha256(raw).hexdigest(), payload_schema={"type": "object",
            "properties": {"task": {"type": "string"}}, "required": ["task"],
            "additionalProperties": False})


def test_hella_preserves_bytes_and_executes_native_checked_operation():
    runner = TypedWolandOperad(native_host=RustSymbolGameHost())
    source = packet()
    receipt = runner.execute("woland.hella.sanitize.v1", [source])
    assert receipt.refusal is None
    assert receipt.native_term_id and len(receipt.steps) == 1
    assert receipt.output["source"]["raw_base64"] == source.raw_base64
    assert receipt.output["payload"] == {"task": "retain exactly"}
    assert receipt.output["authority_effect"] == "None"


@pytest.mark.parametrize("raw", [b"\xff", b'{"task":"one","task":"two"}',
    b'{"task":1}', b'{"task":"ok","extra":0}'])
def test_hella_refuses_malformed_input_without_rewriting_it(raw):
    runner = TypedWolandOperad(native_host=RustSymbolGameHost())
    source = packet(raw)
    receipt = runner.execute("woland.hella.sanitize.v1", [source])
    assert receipt.refusal is not None and not receipt.steps
    assert base64.b64decode(source.raw_base64) == raw


class IdeCapture:
    """Local test transport: returns actual bound bytes through the PFP port."""

    def __init__(self, answer=4):
        self.answer, self.calls = answer, []

    def generate_candidate(self, prompt):
        self.calls.append(prompt)
        fields = prompt.response_schema["properties"]
        return json.dumps({key: fields[key]["const"] for key in
            ("task_id", "attempt_id", "input_sha256")} | {"answer": self.answer})


def contract():
    return Contract(task_id="sum", objective="Compute the sum of the supplied integers",
        constraints=("Use the original integers",), acceptance=("Exact sum",),
        answer_schema={"type": "integer"})


def test_begemot_uses_prepared_pfp_port_and_retains_unverified_candidate():
    provider = IdeCapture()
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), provider=provider)
    receipt = runner.execute("woland.begemot.propose.v1", [contract(),
        Context(task_id="sum", attempt_id="attempt-1", public_data={"integers": [2, 2]})])
    assert receipt.refusal is None and len(provider.calls) == 1
    candidate = CandidateProposal.model_validate_json(json.dumps(receipt.output))
    assert candidate.payload_bytes() == b"4\n"
    assert candidate.pfp_record["evidence_grade"] == "UNVERIFIED"
    assert candidate.pfp_record["schema_valid"] is True
    assert receipt.steps[0].execution["cost_micro_usd"] is None


class SumChecker:
    def __init__(self):
        self.calls = []

    def check_candidate(self, **kwargs):
        from omega_engine_operations.domain.rop.result import Ok
        from omega_engine_woland.domain.evidence import CandidateCheckV1, CheckerVerdict
        self.calls.append(kwargs)
        verdict = CheckerVerdict.ACCEPTED if json.loads(kwargs["candidate_bytes"]) == 4 else CheckerVerdict.REJECTED
        digest = "sha256:" + sha256(kwargs["candidate_bytes"]).hexdigest()
        raw = json.dumps({"candidate_id": kwargs["candidate_id"],
            "candidate_content_sha256": digest, "checker_id": "sum-v1", "verdict": verdict.value}).encode()
        return Ok(CandidateCheckV1(verdict, kwargs["candidate_id"], digest, "sum-v1",
            "sha256:" + sha256(raw).hexdigest(), raw, "Compared exact integer sum"))


def test_koroviev_calls_host_owned_checker_for_the_actual_candidate():
    truth = GroundTruth(task_id="sum", checker_id="sum-v1", reference_sha256="a" * 64)
    checker = SumChecker()
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(),
        provider=IdeCapture(5), candidate_checker=checker, ground_truth=truth)
    proposal = runner.execute("woland.begemot.propose.v1", [contract(),
        Context(task_id="sum", attempt_id="a", public_data={"integers": [2, 2]})])
    audit = runner.execute("woland.koroviev.audit.v1", [proposal.output, truth])
    assert audit.refusal is None and len(checker.calls) == 1
    assert audit.output["check"]["verdict"] == "REJECTED"
    assert audit.output["check"]["candidate_content_sha256"] == "sha256:" + sha256(b"5\n").hexdigest()
    assert "reference_sha256" not in runner.provider.calls[0].user


def primal():
    return PrimalResidual(task_id="triangle", carrier_id="triangle-v1",
        ordered_vertices=("a", "b", "c"), ordered_edges=("ab", "bc", "ac"),
        d0=(("-1", "1", "0"), ("0", "-1", "1"), ("-1", "0", "1")),
        omega=("1", "0", "0"), alpha=("0", "0", "0"),
        residual=("1", "0", "0"), value="1")


def test_margarita_replays_existing_exact_certificate():
    from omega_engine_pfp.ffi import RustSymbolGameHost as ExactHost
    source = primal()
    dual = DualMultiplier(primal_sha256=value_digest(source.model_dump(mode="json")),
        values=("1", "1", "-1"))
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(),
        exact_host=ExactHost())
    receipt = runner.execute("woland.margarita.verify-duality.v1", [source, dual])
    assert receipt.refusal is None
    assert receipt.output["value"] == "1"
    assert receipt.output["native_result"]["result"]["accepted"] is True
    assert receipt.output["scope"] == "EXACT_UNWEIGHTED_L1_CERTIFICATE"


def test_declarations_refine_existing_colours_without_claiming_admission():
    from omega_engine_woland.infrastructure.typed_operad import operation_declarations
    from omega_engine.moscow.operads.domain.ddc_execution.constants import (
        ADMITTED_FINITE_COLOURS,
    )
    declarations = operation_declarations()
    assert tuple(str(op.operation_id) for op in declarations) == (
        "woland.hella.sanitize.v1", "woland.begemot.propose.v1", "woland.koroviev.audit.v1",
        "woland.margarita.verify-duality.v1", "woland.session.insert-checked-hint.v1")
    for operation in declarations:
        assert operation.lifecycle.validation.value == "Unchecked"
        assert operation.lifecycle.admission.value == "Unadmitted"
        assert all(str(port.colour_id) in ADMITTED_FINITE_COLOURS for port in (*operation.inputs, operation.output))
    assert declarations[1].inputs[0].schema_ref != declarations[1].inputs[1].schema_ref


def test_declarations_bind_actual_host_effects_without_widening_guidance_effects():
    from dataclasses import replace

    from omega_engine_woland.infrastructure.typed_operad import operation_declarations
    from omega_engine.moscow.operads.application.commands.compile_catalog import (
        operation_content_digest,
    )
    from omega_engine.moscow.operads.application.woland_candidate_plan import (
        _CAPABILITY_NAME,
    )
    operations = {str(op.operation_id): op for op in operation_declarations()}
    assert operations["woland.hella.sanitize.v1"].effects == ()
    assert operations["woland.hella.sanitize.v1"].tool_refs == ()
    expected = {
        "woland.begemot.propose.v1": "python:omega_engine_pfp/domain/kernel/ports.py:generate_candidate",
        "woland.koroviev.audit.v1": "python:omega_engine_woland/domain/ports.py:check_candidate",
        "woland.margarita.verify-duality.v1": "python:omega_engine_pfp/ffi.py:verify_l1_certificate",
    }
    for operation_id, method in expected.items():
        operation = operations[operation_id]
        assert operation.tool_refs == (method,)
        assert operation.effects == ("invoke:" + method,)
        assert all(_CAPABILITY_NAME.fullmatch(name) for name in (*operation.effects, *operation.tool_refs))
        assert operation_content_digest(operation) != operation_content_digest(replace(operation, effects=()))


def test_sanitized_packet_cannot_substitute_another_payload():
    from omega_engine_woland.infrastructure.operad_contracts import SanitizedPacket
    with pytest.raises(ValueError, match="SOURCE_MISMATCH"):
        SanitizedPacket(source=packet(), payload={"task": "substituted"},
            payload_sha256=value_digest({"task": "substituted"}))


def test_native_failure_refuses_before_proposer_dispatch():
    class FailedNative:
        def invoke_runtime(self, *args):
            raise OSError("checker process unavailable")
    provider = IdeCapture()
    receipt = TypedWolandOperad(native_host=FailedNative(), provider=provider).execute(
        "woland.begemot.propose.v1", [contract(), Context(task_id="sum", attempt_id="a", public_data={})])
    assert receipt.refusal is not None and provider.calls == []


@pytest.mark.parametrize("context", [None, {"task_id": "sum", "attempt_id": "a", "public_data": {}, "authority_effect": "Promote"}])
def test_invalid_values_refuse_before_native_or_provider(context):
    provider = IdeCapture()
    result = TypedWolandOperad(provider=provider).execute("woland.begemot.propose.v1", [contract(), context])
    assert result.refusal.code == "OPERAND_INVALID" and not provider.calls


def test_malformed_reply_is_retained_without_creating_candidate():
    class Malformed(IdeCapture):
        def generate_candidate(self, prompt):
            self.calls.append(prompt)
            return "not JSON"
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), provider=Malformed())
    result = runner.execute("woland.begemot.propose.v1", [contract(),
        Context(task_id="sum", attempt_id="a", public_data={})])
    assert result.refusal and result.output is None
    assert base64.b64decode(runner.last_pfp_record["raw_reply_base64"]) == b"not JSON"
    assert runner.last_pfp_record["schema_valid"] is False


@pytest.mark.parametrize("change", ["public_data", "ground_truth", "candidate"])
def test_koroviev_rejects_stale_or_substituted_inputs_before_checking(change):
    from copy import deepcopy
    truth = GroundTruth(task_id="sum", checker_id="sum-v1", reference_sha256="a" * 64)
    checker = SumChecker()
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), provider=IdeCapture(),
        candidate_checker=checker, ground_truth=truth)
    proposal = runner.execute("woland.begemot.propose.v1", [contract(),
        Context(task_id="sum", attempt_id="a", public_data={"integers": [2, 2]})]).output
    altered = deepcopy(proposal)
    if change == "public_data":
        altered["context"]["public_data"] = {"integers": [2, 3]}
    elif change == "ground_truth":
        truth = truth.model_copy(update={"reference_sha256": "b" * 64})
    else:
        altered["artifact"]["candidate_id"] = "c" * 64
    result = runner.execute("woland.koroviev.audit.v1", [altered, truth])
    assert result.refusal and checker.calls == []


def test_koroviev_rejects_check_metadata_that_disagrees_with_receipt():
    from dataclasses import replace

    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.domain.evidence import CheckerVerdict
    class PoisonedChecker(SumChecker):
        def check_candidate(self, **kwargs):
            actual = super().check_candidate(**kwargs).unwrap()
            return Ok(replace(actual, verdict=CheckerVerdict.ACCEPTED))
    truth = GroundTruth(task_id="sum", checker_id="sum-v1", reference_sha256="a" * 64)
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), provider=IdeCapture(5),
        candidate_checker=PoisonedChecker(), ground_truth=truth)
    proposal = runner.execute("woland.begemot.propose.v1", [contract(),
        Context(task_id="sum", attempt_id="a", public_data={})]).output
    result = runner.execute("woland.koroviev.audit.v1", [proposal, truth])
    assert result.refusal and "CHECKER_RECEIPT_MISMATCH" in runner.last_refusal.message


@pytest.mark.parametrize("y", [("1", "0", "0"), ("2", "2", "-2"), ("0", "0", "0")])
def test_margarita_refuses_infeasible_or_nonoptimal_witnesses(y):
    from omega_engine_pfp.ffi import RustSymbolGameHost as ExactHost
    source = primal()
    dual = DualMultiplier(primal_sha256=value_digest(source.model_dump(mode="json")), values=y)
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), exact_host=ExactHost())
    assert runner.execute("woland.margarita.verify-duality.v1", [source, dual]).refusal


@pytest.mark.parametrize("field,value", [("alpha", (True, "0", "0")),
    ("omega", ("2/2", "0", "0")), ("ordered_edges", ("ab", "ab", "ac")),
    ("residual", ("0", "0", "0"))])
def test_primal_wire_requires_exact_canonical_numbers_and_real_residual(field, value):
    record = primal().model_dump(mode="json")
    record[field] = list(value)
    with pytest.raises(ValueError):
        PrimalResidual.model_validate_json(json.dumps(record))


def test_margarita_rejects_changed_basis_before_native_certificate_call():
    class NeverExact:
        def verify_l1_certificate(self, *args):
            pytest.fail("stale problem must refuse before exact check")
    source = primal()
    dual = DualMultiplier(primal_sha256=value_digest(source.model_dump(mode="json")), values=("1", "1", "-1"))
    changed = source.model_copy(update={"ordered_vertices": ("c", "b", "a")})
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), exact_host=NeverExact())
    result = runner.execute("woland.margarita.verify-duality.v1", [changed, dual])
    assert result.refusal and "DUAL_PROBLEM_BINDING_MISMATCH" in runner.last_refusal.message


def test_margarita_rejects_poisoned_native_result():
    from omega_engine_operations.domain.rop.result import Ok
    class PoisonedExact:
        def verify_l1_certificate(self, *args):
            return Ok({"action": "verify_l1_certificate", "success": True, "result": {
                "accepted": True, "certificate": {"dual_value": "0", "residual": {
                    "l1": "0", "vector": ["0", "0", "0"]}}}})
    source = primal()
    dual = DualMultiplier(primal_sha256=value_digest(source.model_dump(mode="json")), values=("1", "1", "-1"))
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), exact_host=PoisonedExact())
    result = runner.execute("woland.margarita.verify-duality.v1", [source, dual])
    assert result.refusal and "EXACT_CERTIFICATE_RESULT_MISMATCH" in runner.last_refusal.message
