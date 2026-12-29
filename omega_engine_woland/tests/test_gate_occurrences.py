"""Actual native negatives bind the executed value and stop parent effects."""

import hashlib
import json
import os
from dataclasses import replace

import pytest

from omega_engine_woland.infrastructure.gate_occurrences import (
    GateCheckScope,
    GateSubjectBinding,
    NativeGateOccurrenceChecker,
)
from omega_engine_woland.infrastructure.teamwork_native_gates import bind_native_gate_check
from omega_engine_woland.domain.native_gate_check import native_digest
from omega_engine.moscow.operads.skill_operad.resolver.native_runtime import run_native
from omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory import (
    HostBinding, OpInventory, OpSpec, SkillDecomposition, Wire,
)


def transport(origin, received):
    return {"snapshot_id": "executed-node-output", "origin_payload_utf8": origin,
        "payload_utf8": received,
        "origin_checksum": "sha256:" + hashlib.sha256(origin.encode()).hexdigest(),
        "payload_checksum": "sha256:" + hashlib.sha256(received.encode()).hexdigest(),
        "origin_coordinates": ["task"], "retained_coordinates": ["task"],
        "dropped_coordinates": []}


def setup(gate="PFP-14-NATASHA", attempt="attempt-1"):
    wire = Wire(op="consume", args=(Wire(op="prepare", args=("State",)),))
    inventory = OpInventory(schema_version="omega.oewas.op_inventory.v3", skills=(
        SkillDecomposition(skill_id="finite-transport", wiring=wire, ops=(
            OpSpec(op_id="prepare", summary="Expose the executed transport pair",
                inputs=("State",), output="State", binding=HostBinding(target="test:prepare")),
            OpSpec(op_id="consume", summary="An effect after checked preparation",
                inputs=("State",), output="Audit", binding=HostBinding(target="test:consume")))),))
    checker = NativeGateOccurrenceChecker(
        selection=bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"]),
        scope=GateCheckScope("original-task", attempt, b"Preserve the exact task bytes."),
        bindings=(GateSubjectBinding("prepare", gate),))
    return wire, inventory, checker


@pytest.mark.parametrize("runner", [run_native])
def test_actual_negative_projects_to_root_profile_before_parent_dispatch(runner):
    wire, inventory, checker = setup()
    consumed = []
    receipt = runner(inventory, wire, [{"original": "Do not erase", "received": "Erase"}],
        {"prepare": lambda value: transport(value["original"], value["received"]),
         "consume": lambda value: consumed.append(value)}, {}, occurrence_checker=checker)
    assert not receipt.completed and receipt.refusal.code == "CHECKED_OCCURRENCE_REJECTED"
    assert consumed == [] and len(receipt.steps) == 1
    bottom = receipt.null_tree
    assert bottom.root_inputs == ("State",) and bottom.root_output == "Audit"
    label = bottom.rejected_occurrences[0]
    invocation = bottom.invocations[0]
    assert label.gate_id == "PFP-14-NATASHA"
    assert label.finding_code == "CONTEXT_TRANSPORT_CORRUPTED"
    assert label.invocation_digest == invocation.digest()
    assert invocation.ordinal == 0 and invocation.op_id == "prepare"
    assert json.loads(invocation.output_json) == transport("Do not erase", "Erase")
    assert receipt.to_json()["schema"] == ("omega.oewas.run_receipt.v5" if runner is run_native else "omega.oewas.run_receipt.v4")
    assert receipt.to_json()["output"] is None
    assert checker.replay_rejection(invocation, label) is True


def test_benign_transport_continues_without_inventing_rejection():
    wire, inventory, checker = setup()
    receipt = run_native(inventory, wire, ["Keep α→β"],
        {"prepare": lambda value: transport(value, value), "consume": lambda value: "checked"},
        {}, occurrence_checker=checker)
    assert receipt.completed and receipt.output == "checked" and receipt.null_tree is None
    assert len(checker.observations) == 1


@pytest.mark.parametrize("payload", [{"snapshot_id": "missing"},
    {"packet_id": "upstream", "is_refused": True, "refusal_code": "CONTEXT_TRANSPORT_CORRUPTED"}])
def test_unavailable_or_forwarded_reason_is_not_a_checked_negative(payload):
    gate = "PFP-13-WOLAND" if "is_refused" in payload else "PFP-14-NATASHA"
    wire, inventory, checker = setup(gate)
    consumed = []
    receipt = run_native(inventory, wire, ["source"],
        {"prepare": lambda _: payload, "consume": lambda value: consumed.append(value)},
        {}, occurrence_checker=checker)
    assert not receipt.completed and receipt.null_tree is None and not consumed
    assert receipt.refusal.code == "OCCURRENCE_CHECK_UNAVAILABLE"


def test_stale_candidate_attempt_or_native_capture_cannot_reuse_a_rejection():
    wire, inventory, checker = setup()
    receipt = run_native(inventory, wire, ["source"],
        {"prepare": lambda _: transport("original", "changed"), "consume": lambda _: "effect"},
        {}, occurrence_checker=checker)
    invocation, label = receipt.null_tree.invocations[0], receipt.null_tree.rejected_occurrences[0]
    with pytest.raises(ValueError):
        checker.replay_rejection(replace(invocation, output_json=json.dumps({"invented": True})), label)
    _, _, different_attempt = setup(attempt="attempt-2")
    with pytest.raises(ValueError):
        different_attempt.replay_rejection(invocation, label)
    scope = json.loads(label.scope_json)
    scope["capture"]["response"]["result"]["outcome"]["diagnostics"] = "forged"
    with pytest.raises(ValueError):
        checker.replay_rejection(invocation, replace(label, scope_json=json.dumps(scope,sort_keys=True,separators=(",",":"))))


def test_json_metadata_cannot_activate_the_host_checker():
    wire, inventory, _checker = setup()
    fake = {"rejected_occurrences": [{"gate_id": "PFP-14-NATASHA"}]}
    receipt = run_native(inventory, wire, ["source"],
        {"prepare": lambda _: fake, "consume": lambda value: value}, {})
    assert receipt.completed and receipt.output == fake and receipt.null_tree is None


def test_operator_specification_pin_is_checked_before_dispatch():
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        specification_sha256={"PFP-14-NATASHA": "sha256:" + "0" * 64})
    with pytest.raises(ValueError, match="SPECIFICATION"):
        NativeGateOccurrenceChecker(selection=selection,
            scope=GateCheckScope("original-task", "attempt-1", b"Preserve the exact task bytes."),
            bindings=(GateSubjectBinding("prepare", "PFP-14-NATASHA"),))


def rejected_pair():
    wire, inventory, checker = setup()
    payload = transport("original", "changed")
    receipt = run_native(inventory, wire, [payload],
        {"prepare": lambda value: value, "consume": lambda _: "effect"}, {},
        occurrence_checker=checker)
    return checker, receipt.null_tree.invocations[0], receipt.null_tree.rejected_occurrences[0]


def test_equal_values_do_not_rebind_output_finding_to_operand_coordinate():
    _checker, invocation, label = rejected_pair()
    rerouted = NativeGateOccurrenceChecker(
        selection=bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"]),
        scope=GateCheckScope("original-task", "attempt-1", b"Preserve the exact task bytes."),
        bindings=(GateSubjectBinding("prepare", "PFP-14-NATASHA", 0),))
    assert json.loads(invocation.args_json)[0] == json.loads(invocation.output_json)
    with pytest.raises(ValueError, match="SCOPE"):
        rerouted.replay_rejection(invocation, label)


def test_rehashed_nested_binary_cannot_forge_retained_native_provenance():
    checker, invocation, label = rejected_pair()
    scope = json.loads(label.scope_json)
    scope["capture"]["binary"]["sha256"] = "0" * 64
    changed = replace(label, evidence_digest=native_digest(scope["capture"]),
        scope_json=json.dumps(scope, sort_keys=True, separators=(",", ":")))
    with pytest.raises(ValueError, match="BINARY"):
        checker.replay_rejection(invocation, changed)


def test_declared_source_changes_refuse_before_another_gate_evaluation(tmp_path):
    source = tmp_path / "checker-source.txt"
    source.write_text("selected source", encoding="utf-8")
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        source_paths=(source,))
    checker = NativeGateOccurrenceChecker(selection=selection,
        scope=GateCheckScope("original-task", "attempt-1", b"Preserve the exact task bytes."),
        bindings=(GateSubjectBinding("prepare", "PFP-14-NATASHA"),))
    source.write_text("changed source", encoding="utf-8")
    _, invocation, _ = rejected_pair()
    with pytest.raises(ValueError):
        checker(invocation)
    assert checker.observations == ()


def test_external_witness_configuration_is_not_silently_substituted(tmp_path):
    external = tmp_path / "witness.json"
    external.write_text(json.dumps(transport("external", "external")), encoding="utf-8")
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        witness_path=external)
    with pytest.raises(ValueError, match="EXTERNAL_OBSERVER_NOT_SUPPORTED"):
        NativeGateOccurrenceChecker(selection=selection,
            scope=GateCheckScope("original-task", "attempt-1", b"Preserve the exact task bytes."),
            bindings=(GateSubjectBinding("prepare", "PFP-14-NATASHA"),))


@pytest.mark.parametrize("gate,code", [
    ("PFP-02-KOROVIEV", "LGGR_DEFECT_DETECTED"),
    ("PFP-06-MARGARITA", "DUAL_CERTIFICATE_INVALID"),
    ("PFP-06-MARGARITA", "TIER_CERTIFICATE_INVALID"),
    ("PFP-10-ANNUSHKA", "ORIENTATION_INVARIANCE_FAILED"),
])
def test_each_selected_negative_branch_checks_actual_operands_before_parent(gate, code):
    base = {"carrier": {"vertices": ["v"], "edges": ["e"], "faces": ["f"]},
        "omega": [0], "d0": [[0]], "d1": [[1]]}
    dual = {**base, "alpha": [0], "dual_witness": [0], "ordered_basis": [0],
        "tie_break_certificates": [{"upper": [0], "lower": [0], "prefix": [], "norm_multiplier": 0}]}
    if code == "LGGR_DEFECT_DETECTED":
        payload = {**base, "omega": [1]}
    elif code == "DUAL_CERTIFICATE_INVALID":
        payload = {**dual, "dual_witness": [2]}
    elif code == "TIER_CERTIFICATE_INVALID":
        payload = {**dual, "ordered_basis": [1]}
    else:
        payload = {**dual, "fuzz_iterations": 1, "perturbations": [{"edge_permutation": [0],
            "edge_signs": [-1], "omega": [0], "d0": [[0]], "d1": [[1]]}]}
    wire, inventory, _ = setup(gate)
    checker = NativeGateOccurrenceChecker(
        selection=bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"]),
        scope=GateCheckScope("original-task", "attempt-1", b"Preserve the exact task bytes."),
        bindings=(GateSubjectBinding("prepare", gate, 0),))
    consumed = []
    receipt = run_native(inventory, wire, [payload],
        {"prepare": lambda value: value, "consume": lambda value: consumed.append(value)}, {},
        occurrence_checker=checker)
    assert not consumed and receipt.refusal.code == "CHECKED_OCCURRENCE_REJECTED"
    label = receipt.null_tree.rejected_occurrences[0]
    assert label.finding_code == code
    assert checker.replay_rejection(receipt.null_tree.invocations[0], label)


def diagnostic_receipt(gate_id, payload, *, code="GATE_WITNESS_UNMEASURED", profile=None):
    """Synthetic wire for testing the pure classifier, never executed evidence."""
    raw = json.dumps(payload, sort_keys=True, ensure_ascii=True, allow_nan=False).encode()
    receipt = {"schema": "woland.pfp.gate-receipt.v1", "gate_id": gate_id,
        "status": "HOLD" if code == "GATE_WITNESS_UNMEASURED" else "REFUSE",
        "refusal_code": code, "diagnostics": "Synthetic classifier control", "witness": None,
        "input_sha256": "sha256:" + hashlib.sha256(raw).hexdigest(),
        "input_digest_profile": "python-sorted-spaced-ascii-json-v1",
        "specification_sha256": "sha256:" + "a" * 64, "authority_effect": "None",
        "can_authorize": False, "general_theorem_verified": False, "diagnostic_only": True,
        "observation_authentication": "owning_host_ports", "scope": "synthetic finite control"}
    if profile:
        receipt[profile] = payload[profile]
        receipt["observation_authentication"] = "unsigned_host_capture" if profile == "resource_profile" else "not_admitted"
    return receipt


def test_all22_capabilities_are_immutable_and_missing_evidence_is_not_rejection():
    from omega_engine_woland.domain.native_gate_check import PRIMARY_GATE_IDS
    from omega_engine_woland.infrastructure.gate_occurrences import (
        classify_gate_outcome, gate_capabilities,
    )
    capabilities = gate_capabilities()
    assert tuple(row.gate_id for row in capabilities) == PRIMARY_GATE_IDS
    assert len(capabilities) == 22
    for row in capabilities:
        result = classify_gate_outcome(row.gate_id, {}, diagnostic_receipt(row.gate_id, {}))
        assert result.status == "MISSING_WITNESS"
        assert result.evidence_grade == "UNAVAILABLE"
        with pytest.raises((ValueError, TypeError)):
            row.gate_id = "PFP-UNKNOWN"
    assert capabilities[2].finite_failure_codes == ()
    assert capabilities[2].policy_failure_codes == ()


@pytest.mark.parametrize("number,code,status,grade", [
    (1, "UNADMITTED_PACKET", "ATTEMPT_POLICY_FAILURE", "BOUND_ATTEMPT_POLICY_FAILURE"),
    (2, "LGGR_DEFECT_DETECTED", "FINITE_PREDICATE_FAILURE", "FINITE_BOUND_PREDICATE_FAILURE"),
    (4, "RESOURCE_EXHAUSTED", "ATTEMPT_POLICY_FAILURE", "BOUND_ATTEMPT_POLICY_FAILURE"),
    (12, "COWARDICE_DETECTED", "ATTEMPT_POLICY_FAILURE", "BOUND_ATTEMPT_POLICY_FAILURE"),
    (14, "CONTEXT_TRANSPORT_CORRUPTED", "FINITE_PREDICATE_FAILURE", "FINITE_BOUND_PREDICATE_FAILURE"),
    (21, "TRUTH_REPAIR_INADMISSIBLE", "FINITE_PREDICATE_FAILURE", "FINITE_BOUND_PREDICATE_FAILURE"),
])
def test_pure_classifier_keeps_policy_and_finite_failure_grades_distinct(number, code, status, grade):
    from omega_engine_woland.domain.native_gate_check import PRIMARY_GATE_IDS
    from omega_engine_woland.infrastructure.gate_occurrences import classify_gate_outcome
    gate = PRIMARY_GATE_IDS[number - 1]
    result = classify_gate_outcome(gate, {}, diagnostic_receipt(gate, {}, code=code))
    assert result.status == status and result.evidence_grade == grade
    assert result.to_json()["reason"]
    assert not hasattr(result, "invocation_digest")


def test_pure_classifier_never_promotes_forwarded_untrusted_or_invalid_wire():
    from omega_engine_woland.infrastructure.gate_occurrences import classify_gate_outcome
    forwarded = {"is_refused": True, "packet_id": "p", "refusal_code": "DUAL_CERTIFICATE_INVALID"}
    gate = "PFP-13-WOLAND"
    assert classify_gate_outcome(gate, forwarded, diagnostic_receipt(gate, forwarded,
        code="DUAL_CERTIFICATE_INVALID")).status == "FORWARDED_REFUSAL"
    gate = "PFP-15-JEREMY"
    assert classify_gate_outcome(gate, {}, diagnostic_receipt(gate, {},
        code="PROCESS_EXECUTION_FAILED")).status == "UNTRUSTED_OBSERVATION"
    profile = {"process_profile": "woland.host-process.v1"}
    assert classify_gate_outcome(gate, profile, diagnostic_receipt(gate, profile,
        code="EIS_AUTH_BAD_POLICY", profile="process_profile")).status == "UNTRUSTED_OBSERVATION"
    gate = "PFP-14-NATASHA"
    wrong = diagnostic_receipt(gate, {})
    wrong["input_sha256"] = "sha256:" + "0" * 64
    assert classify_gate_outcome(gate, {}, wrong).status == "INVALID_INPUT_OR_BINDING"
    assert classify_gate_outcome(gate, {"snapshot_id": False},
        diagnostic_receipt(gate, {"snapshot_id": False})).status == "INVALID_INPUT_OR_BINDING"


@pytest.mark.parametrize("gate_id", ["PFP-15-JEREMY", "PFP-20-APHRANIUS"])
@pytest.mark.parametrize("exit_code", [0, 3])
def test_actual_selected_process_owner_binds_candidate_and_replay_never_dispatches(tmp_path, monkeypatch, exit_code, gate_id):
    from omega_engine_woland.tests.test_teamwork_process_observation import observed_action
    from omega_engine_woland.infrastructure import teamwork_intelligence_host as owner
    action, actual_check, retained = observed_action(tmp_path, exit_code=exit_code)
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        process_observer=action.native_gate_check.process_observer)
    retained = retained.model_copy(update={"native_gate_check": selection})
    checker = NativeGateOccurrenceChecker(selection=selection,
        scope=GateCheckScope(action.initial_task_id, retained.action_id, action.objective.encode()),
        bindings=(GateSubjectBinding("prepare", gate_id, candidate_field="candidate_content"),),
        action_context=retained)
    wire, inventory, _ = setup()
    consumed = []
    monkeypatch.setattr(owner, "_execute_recheck", lambda *a, **k: pytest.fail("post-check redispatched an owner"))
    receipt = run_native(inventory, wire, [{"candidate_content": action.candidate}],
        {"prepare": lambda value: value, "consume": lambda value: consumed.append(value)}, {}, occurrence_checker=checker)
    assert actual_check.check.exit_status == exit_code
    if exit_code:
        assert receipt.refusal.code == "CHECKED_OCCURRENCE_REJECTED" and not consumed
        label = receipt.null_tree.rejected_occurrences[0]
        assert json.loads(label.scope_json)["evidence_grade"] == "BOUND_ATTEMPT_POLICY_FAILURE"
        assert checker.replay_rejection(receipt.null_tree.invocations[0], label)
    else:
        assert receipt.completed and len(consumed) == 1


def test_selected_owner_requires_actual_action_and_rejects_stale_candidate(tmp_path):
    from omega_engine_woland.tests.test_teamwork_process_observation import observed_action
    action, _, retained = observed_action(tmp_path)
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        process_observer=action.native_gate_check.process_observer)
    scope = GateCheckScope(action.initial_task_id, retained.action_id, action.objective.encode())
    bindings = (GateSubjectBinding("prepare", "PFP-15-JEREMY", candidate_field="candidate_content"),)
    with pytest.raises(ValueError, match="ACTUAL_ACTION_REQUIRED"):
        NativeGateOccurrenceChecker(selection=selection, scope=scope, bindings=bindings)
    retained = retained.model_copy(update={"native_gate_check": selection})
    checker = NativeGateOccurrenceChecker(selection=selection, scope=scope, bindings=bindings, action_context=retained)
    wire, inventory, _ = setup()
    receipt = run_native(inventory, wire, [{"candidate_content": "Different candidate"}],
        {"prepare": lambda value: value, "consume": lambda _: pytest.fail("unbound candidate continued")}, {},
        occurrence_checker=checker)
    assert receipt.refusal.code == "OCCURRENCE_CHECK_UNAVAILABLE" and receipt.null_tree is None
    bad_scope = GateCheckScope(action.initial_task_id, retained.action_id, b"Different original task")
    with pytest.raises(ValueError, match="ACTION_SCOPE_CHANGED"):
        NativeGateOccurrenceChecker(selection=selection, scope=bad_scope, bindings=bindings, action_context=retained)
    with pytest.raises(ValueError, match="ACTION_SCOPE_CHANGED"):
        NativeGateOccurrenceChecker(selection=selection,
            scope=GateCheckScope(action.initial_task_id, "different-action-attempt", action.objective.encode()),
            bindings=bindings, action_context=retained)


def test_selected_process_without_retained_measurement_never_reexecutes_or_creates_bottom(tmp_path, monkeypatch):
    from omega_engine_woland.tests.test_teamwork_process_observation import observed_action
    from omega_engine_woland.infrastructure import teamwork_intelligence_host as owner
    action, _, retained = observed_action(tmp_path)
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        process_observer=action.native_gate_check.process_observer)
    retained = retained.model_copy(update={"native_gate_check": selection, "native_host_observations": ()})
    checker = NativeGateOccurrenceChecker(selection=selection,
        scope=GateCheckScope(action.initial_task_id, retained.action_id, action.objective.encode()),
        bindings=(GateSubjectBinding("prepare", "PFP-20-APHRANIUS", candidate_field="candidate_content"),),
        action_context=retained)
    monkeypatch.setattr(owner, "_execute_recheck", lambda *a, **k: pytest.fail("missing measurement dispatched a command"))
    wire, inventory, _ = setup()
    receipt = run_native(inventory, wire, [{"candidate_content": action.candidate}],
        {"prepare": lambda value: value, "consume": lambda _: pytest.fail("unmeasured owner continued")}, {},
        occurrence_checker=checker)
    assert receipt.refusal.code == "OCCURRENCE_CHECK_UNAVAILABLE" and receipt.null_tree is None
    assert len(checker.observations) == 1


def test_actual_selected_kernel_failed_build_is_scoped_attempt_not_false_theorem(tmp_path):
    from omega_engine_woland.tests.test_teamwork_kernel_observation import configured_action, projected
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import _execute_recheck
    action = configured_action(tmp_path, proof="theorem observed_truth : True := by\n  exact False.elim (by trivial)\n")
    result = _execute_recheck(action)
    assert result.check.exit_status == 0
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        kernel_check=action.native_gate_check.kernel_check)
    retained = projected(action, result).model_copy(update={"native_gate_check": selection})
    checker = NativeGateOccurrenceChecker(selection=selection,
        scope=GateCheckScope(action.initial_task_id, retained.action_id, action.objective.encode()),
        bindings=(GateSubjectBinding("prepare", "PFP-07-THE-MASTER", candidate_field="candidate_content"),),
        action_context=retained)
    wire, inventory, _ = setup()
    receipt = run_native(inventory, wire, [{"candidate_content": action.candidate}],
        {"prepare": lambda value: value, "consume": lambda _: pytest.fail("failed certificate continued")}, {},
        occurrence_checker=checker)
    assert receipt.refusal.code == "CHECKED_OCCURRENCE_REJECTED", receipt.refusal
    label = receipt.null_tree.rejected_occurrences[0]
    assert label.finding_code == "KERNEL_EXECUTION_FAILED"
    assert json.loads(label.scope_json)["evidence_grade"] == "BOUND_ATTEMPT_POLICY_FAILURE"
    assert checker.replay_rejection(receipt.null_tree.invocations[0], label)


@pytest.mark.parametrize("times_out", [False, True])
def test_actual_selected_resource_owner_preserves_single_execution_and_policy_scope(tmp_path, monkeypatch, times_out):
    from pathlib import Path
    from omega_engine_pfp.infrastructure.sandbox.local_process_sandbox import LocalProcessSandbox
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import _execute_recheck, bind_acceptance
    from omega_engine_woland.tests.test_teamwork_resource_observation import configured, next_gate
    action = configured(tmp_path, timeout_ms=100 if times_out else 5000)
    counter = tmp_path / "count.txt"
    script = Path(action.check_command[1])
    script.write_text(f"open({str(counter)!r}, 'a').write('actual call\\n')\n"
        + ("import time; time.sleep(2)\n" if times_out else "print('actual completion')\n"))
    acceptance = bind_acceptance(action.checker_id, action.check_command, source_paths=(script,))
    action = action.model_copy(update={"check_source_id": acceptance.source_id,
        "check_source_paths": acceptance.check_source_paths})
    result = _execute_recheck(action)
    selection = bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        resource_check=action.native_gate_check.resource_check)
    retained = next_gate(action, result).model_copy(update={"native_gate_check": selection})
    checker = NativeGateOccurrenceChecker(selection=selection,
        scope=GateCheckScope(action.initial_task_id, retained.action_id, action.objective.encode()),
        bindings=(GateSubjectBinding("prepare", "PFP-22-RATSLAYER", candidate_field="candidate_content"),),
        action_context=retained)
    monkeypatch.setattr(LocalProcessSandbox, "execute_observed", lambda *a, **k: pytest.fail("resource replay dispatched"))
    wire, inventory, _ = setup()
    receipt = run_native(inventory, wire, [{"candidate_content": action.candidate}],
        {"prepare": lambda value: value, "consume": lambda value: "continued"}, {}, occurrence_checker=checker)
    assert counter.read_text().splitlines() == ["actual call"]
    if times_out:
        assert receipt.refusal.code == "CHECKED_OCCURRENCE_REJECTED", receipt.refusal
        label = receipt.null_tree.rejected_occurrences[0]
        assert label.finding_code == "RESOURCE_LIMIT_EXCEEDED"
        assert json.loads(label.scope_json)["evidence_grade"] == "BOUND_ATTEMPT_POLICY_FAILURE"
        assert checker.replay_rejection(receipt.null_tree.invocations[0], label)
    else:
        assert receipt.completed and receipt.output == "continued", receipt.refusal


def test_candidate_cannot_supply_its_own_trust_policy_or_expected_context():
    wire, inventory, checker = setup("PFP-15-JEREMY")
    receipt = run_native(inventory, wire, [{"process_profile": "woland.host-process.v1",
        "process_trust_policy": {}, "process_expected": {}}],
        {"prepare": lambda value: value, "consume": lambda _: pytest.fail("self-authored trust continued")}, {},
        occurrence_checker=checker)
    assert receipt.refusal.code == "OCCURRENCE_CHECK_UNAVAILABLE" and receipt.null_tree is None
    assert checker.observations == ()


def test_actual_all22_empty_receipts_report_missing_measurements():
    from omega_engine_woland.domain.native_gate_check import PRIMARY_GATE_IDS
    from omega_engine_woland.infrastructure.gate_occurrences import classify_gate_outcome
    from omega_engine_woland.infrastructure.teamwork_native_gates import _host, _invoke
    host, _, _ = _host(bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"]))
    for gate in PRIMARY_GATE_IDS:
        response = _invoke(host, {"operation": "gate_evaluate", "gate_id": gate, "payload": {}, "history_edges": []})
        classification = classify_gate_outcome(gate, {}, response["result"]["outcome"])
        assert classification.status == "MISSING_WITNESS", (gate, classification)


@pytest.mark.parametrize("number", [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22])
def test_actual_finite_payload_classification_uses_real_predicates(number):
    from omega_engine_woland.domain.native_gate_check import PRIMARY_GATE_IDS
    from omega_engine_woland.infrastructure.gate_occurrences import classify_gate_outcome
    from omega_engine_woland.infrastructure.teamwork_native_gates import _host, _invoke
    from omega_engine_woland.tests.test_gate_contracts import finite_payloads
    gate, payload = PRIMARY_GATE_IDS[number - 1], finite_payloads()[number]
    host, _, _ = _host(bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"]))
    response = _invoke(host, {"operation": "gate_evaluate", "gate_id": gate, "payload": payload, "history_edges": []})
    assert response["result"]["outcome"]["status"] == "PASS"
    classified = classify_gate_outcome(gate, payload, response["result"]["outcome"])
    assert classified.status == ("UNTRUSTED_OBSERVATION" if number == 22 else "PASSED_PREDICATE")


@pytest.mark.parametrize("number,expected", [
    (1, "ATTEMPT_POLICY_FAILURE"), (2, "FINITE_PREDICATE_FAILURE"), (3, "MISSING_WITNESS"),
    (4, "ATTEMPT_POLICY_FAILURE"), (5, "ATTEMPT_POLICY_FAILURE"), (6, "FINITE_PREDICATE_FAILURE"),
    (8, "ATTEMPT_POLICY_FAILURE"), (9, "FINITE_PREDICATE_FAILURE"), (10, "FINITE_PREDICATE_FAILURE"),
    (11, "ATTEMPT_POLICY_FAILURE"), (12, "ATTEMPT_POLICY_FAILURE"), (13, "FORWARDED_REFUSAL"),
    (14, "FINITE_PREDICATE_FAILURE"), (16, "FINITE_PREDICATE_FAILURE"), (17, "ATTEMPT_POLICY_FAILURE"),
    (18, "ATTEMPT_POLICY_FAILURE"), (19, "FINITE_PREDICATE_FAILURE"), (21, "FINITE_PREDICATE_FAILURE"),
    (22, "UNTRUSTED_OBSERVATION"),
])
def test_actual_gate_specific_negative_or_unavailable_classification(number, expected):
    from omega_engine_woland.domain.native_gate_check import PRIMARY_GATE_IDS
    from omega_engine_woland.infrastructure.gate_occurrences import classify_gate_outcome
    from omega_engine_woland.infrastructure.teamwork_native_gates import _host, _invoke
    from omega_engine_woland.tests.test_gate_contracts import finite_payloads, sha
    gate, payload = PRIMARY_GATE_IDS[number - 1], finite_payloads()[number]
    changes = {1: {"is_admitted": False}, 2: {"omega": [1]}, 3: {"lift_requested": True},
        4: {"round_number": 11}, 5: {"random_seed_declared": False}, 6: {"dual_witness": [2]},
        8: {"prior_scar_ledger": [{"candidate_hash": payload.get("candidate_hash"), "obstruction_id": "seen"}]},
        9: {"claim_scope": ["not provided by evidence"]}, 11: {"agent_state": "infinite_loop"},
        12: {"has_mock_injection": True}, 13: {"is_refused": True, "refusal_code": "DUAL_CERTIFICATE_INVALID"},
        14: {"payload_utf8": "changed", "payload_checksum": sha("changed")},
        16: {"core_after_utf8": "changed", "core_after_sha256": sha("changed")},
        17: {"self_confidence_score": "1"}, 18: {"open_obligations_count": 1},
        19: {"observed_tip_hash": sha("wrong tip")}, 21: {"sibling_invariants_after": {"seed": "changed"}},
        22: {"elapsed_seconds": 2}}
    payload.update(changes.get(number, {}))
    if number == 10:
        payload["perturbations"][0]["d1"] = [[1]]
    host, _, _ = _host(bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"]))
    response = _invoke(host, {"operation": "gate_evaluate", "gate_id": gate, "payload": payload, "history_edges": []})
    classified = classify_gate_outcome(gate, payload, response["result"]["outcome"])
    assert classified.status == expected, (response, classified)


def test_legacy_occurrence_capture_has_explicit_raw_readback_without_current_replay():
    from omega_engine_woland.infrastructure.gate_occurrences import LEGACY_PROFILE, decode_occurrence_rejection
    checker, invocation, label = rejected_pair()
    scope = json.loads(label.scope_json)
    scope.update(profile=LEGACY_PROFILE, checker_id=LEGACY_PROFILE)
    historical_shape = replace(label, scope_json=json.dumps(scope, sort_keys=True, separators=(",", ":")))
    assert decode_occurrence_rejection(invocation, historical_shape)["profile"] == LEGACY_PROFILE
    with pytest.raises(ValueError, match="LEGACY_READBACK_ONLY"):
        checker.replay_rejection(invocation, historical_shape)
