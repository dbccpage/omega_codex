"""Host-only selected hint composition; fixtures are finite byte/task checkers."""
import json
from pathlib import Path

import pytest
from pydantic import ValidationError

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_woland.domain.contracts.session_rewrite import SessionHintRequest, SessionHintResult, HINT_OPERATION_ID
from omega_engine_woland.infrastructure.typed_operad import TypedWolandOperad, operation_declarations, _token
from omega_engine_woland.tests.test_session_acset import _checked_hint_arguments


def request_and_checker(tmp_path):
    arguments, calls = _checked_hint_arguments(tmp_path)
    checker = arguments.pop("check")
    return SessionHintRequest(**arguments), checker, calls


class NeverProvider:
    def generate_candidate(self, *_args, **_kwargs):
        pytest.fail("host-only selected hint reached a provider")


def test_registered_host_only_hint_executes_actual_checker_and_preserves_source(tmp_path):
    request, checker, calls = request_and_checker(tmp_path)
    original = Path(request.source.path).read_bytes()
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), provider=NeverProvider(), session_hint_checker=checker)
    receipt = runner.execute(HINT_OPERATION_ID, [request])
    assert receipt.refusal is None, receipt.refusal
    result = SessionHintResult.model_validate_json(json.dumps(receipt.output))
    assert calls == [request.source.sha256] and Path(request.source.path).read_bytes() == original
    assert result.original_task_check.accepted and result.original_task_check.outcome == "ACCEPTED"
    assert result.source == request.source and result.request_sha256 == request.wire_digest()
    assert result.parts_after == result.parts_before + 1 and result.links_after == result.links_before + 1
    assert result.boundary_decision == "Preserve" and result.authorized is False
    assert receipt.native_term_id and len(receipt.steps) == 1
    assert len(json.dumps(receipt.output)) < len(original) + 8192
    declaration = next(op for op in operation_declarations() if str(op.operation_id) == HINT_OPERATION_ID)
    assert str(declaration.inputs[0].colour_id) == "Contract"
    assert str(declaration.output.colour_id) == "Receipt"
    assert "domain.contracts.session_rewrite" in declaration.inputs[0].validator_ref


def test_selected_hint_is_an_actual_child_in_existing_native_composition(tmp_path):
    from omega_engine.moscow.operads.skill_operad.resolver.native_runtime import run_native
    from omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory import (
        OpInventory, OpSpec, SkillDecomposition, Wire,
    )
    request, checker, calls = request_and_checker(tmp_path)
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), session_hint_checker=checker)
    declaration = next(op for op in operation_declarations() if str(op.operation_id) == HINT_OPERATION_ID)
    source, target = _token(declaration.inputs[0]), _token(declaration.output)
    wire = Wire(op="hint.consume", args=(Wire(op=HINT_OPERATION_ID, args=(source,)),))
    inventory = OpInventory(schema_version="omega.oewas.op_inventory.v3",
        subcolours={"Contract": (source.split(".", 1)[1],), "Receipt": (target.split(".", 1)[1],)},
        skills=(SkillDecomposition(skill_id="selected-hint-composition", ops=(
            OpSpec(op_id=HINT_OPERATION_ID, summary="Checked original-session hint", inputs=(source,), output=target),
            OpSpec(op_id="hint.consume", summary="Consume checked guidance", inputs=(target,), output="Audit")), wiring=wire),))
    def host_hint(value):
        return runner.insert_checked_session_hint(SessionHintRequest.model_validate_json(json.dumps(value))).model_dump(mode="json")
    def consume(value):
        result = SessionHintResult.model_validate_json(json.dumps(value))
        return {"source_sha256": result.source.sha256, "guidance": list(result.guidance)}
    receipt = run_native(inventory, wire, [request.model_dump(mode="json")],
        {HINT_OPERATION_ID: host_hint, "hint.consume": consume}, {}, host=RustSymbolGameHost())
    assert receipt.refusal is None, receipt.refusal
    assert [step.op_id for step in receipt.steps] == [HINT_OPERATION_ID, "hint.consume"]
    assert calls == [request.source.sha256] and receipt.output["source_sha256"] == request.source.sha256


@pytest.mark.parametrize("failure", ["missing-checker", "stale-source", "wrong-task"])
def test_invalid_binding_or_absent_checker_cannot_run_an_original_check(tmp_path, failure):
    request, checker, calls = request_and_checker(tmp_path)
    if failure == "stale-source":
        source = Path(request.source.path)
        source.write_bytes(source.read_bytes() + b" ")
    elif failure == "wrong-task":
        request = request.model_copy(update={"task": request.task.model_copy(update={"seed": "different task"})})
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(),
        session_hint_checker=None if failure == "missing-checker" else checker)
    receipt = runner.execute(HINT_OPERATION_ID, [request])
    assert receipt.refusal is not None and calls == []
    assert runner.last_refusal is not None


def test_result_cannot_substitute_a_different_source_or_promote_preservation_to_authority(tmp_path):
    request, checker, _ = request_and_checker(tmp_path)
    runner = TypedWolandOperad(native_host=RustSymbolGameHost(), session_hint_checker=checker)
    receipt = runner.execute(HINT_OPERATION_ID, [request])
    assert receipt.refusal is None
    for changed in ({"authorized": True}, {"source": {"path": request.source.path, "sha256": "0" * 64}},
                    {"request_sha256": "0" * 64}):
        with pytest.raises(ValidationError):
            SessionHintResult.model_validate_json(json.dumps({**receipt.output, **changed}))
