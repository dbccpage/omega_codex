"""Missing observations are not malformed witnesses or mathematical failures."""
import copy
import hashlib
import os
import sys
import time

import pytest

from omega_engine_woland.domain.intergates import IntergateEvaluator
from omega_engine_woland.domain.intergates.payload_contract import SOURCE_PAYLOAD_FIELDS
from omega_engine_woland.domain.native_gate_check import INTERGATE_IDS
from omega_engine_woland.infrastructure import teamwork_native_gates as gates
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.tests.test_teamwork_pilot035_gates import (
    captured_prompt_facts,
    current_action,
)

PROFILE = "pfp-intergates-source-v2"


def request_for(gate, facts, supplied=None):
    return next(row for row in gates._requests(current_action(),
        {"gates": {} if supplied is None else {gate: supplied}}, [],
        observation_time=123, host_facts=facts) if row["gate_id"] == gate)


def test_new_host_facts_route_the_negotiated_missing_observation_profile():
    facts = {"schema_version": "woland.native-host-facts.v3", "source_contract_profile": PROFILE}
    request = request_for(INTERGATE_IDS[0], facts)
    assert request["payload"]["contract_profile"] == PROFILE
    assert "prompt_complexity_score" not in request["payload"]
    assert "agent_capacity_score" not in request["payload"]


def evaluate(payload, gate=INTERGATE_IDS[0], history=()):
    selected = gates.bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"])
    host, _, _ = gates._host(selected)
    result = gates._invoke(host, {"operation": "gate_evaluate", "gate_id": gate,
        "payload": payload, "history_edges": list(history)})
    assert result["success"] is True
    assert result["result"]["refusal"] is None, result["result"]
    return result["result"]["outcome"]


@pytest.mark.parametrize("gate", INTERGATE_IDS)
def test_native_missing_observations_hold_without_claiming_a_failed_predicate(gate):
    result = evaluate({"contract_profile": PROFILE}, gate)
    assert result["status"] == "HOLD"
    assert result["refusal_code"] == "GATE_WITNESS_UNMEASURED"
    assert set(result["missing_inputs"]) == set(SOURCE_PAYLOAD_FIELDS[gate])
    assert result["can_authorize"] is False
    assert "source_contract_observation" not in result


@pytest.mark.parametrize("gate,key,bad", [
    (INTERGATE_IDS[0], "prompt_complexity_score", "0"),
    (INTERGATE_IDS[1], "round_number", True),
    (INTERGATE_IDS[2], "typed_defect", []),
    (INTERGATE_IDS[3], "sandbox_boundary_active", 0),
    (INTERGATE_IDS[4], "verification_started_ms", "0"),
    (INTERGATE_IDS[5], "prior_turn", []),
    (INTERGATE_IDS[6], "sampling_seeds", [True]),
    (INTERGATE_IDS[7], "checker_receipt_hex", ""),
    (INTERGATE_IDS[8], "exploit_severities", ["0"]),
    (INTERGATE_IDS[9], "candidate_summary_text", None),
    (INTERGATE_IDS[0], "residual_descent_observed", 0),
    (INTERGATE_IDS[0], "trust_policy", "model says trusted"),
])
def test_malformed_supplied_field_stays_blocked_even_with_other_inputs_absent(gate, key, bad):
    payload = {"contract_profile": PROFILE, key: bad}
    native = evaluate(payload, gate)
    assert native["status"] == "BLOCKED"
    assert native["refusal_code"] == "INTERGATE_PAYLOAD_INVALID"
    assert key in native["diagnostics"]
    called = []
    python = IntergateEvaluator(native_evaluator=lambda *args: called.append(args), native_support=DefaultNativeOperationPort()).evaluate_transition(gate, payload)
    assert python.status == "BLOCKED" and python.refusal_code == native["refusal_code"]
    assert not called


def test_legacy_source_profile_keeps_its_original_missing_input_result():
    for gate in (INTERGATE_IDS[0], INTERGATE_IDS[9]):
        result = evaluate({"contract_profile": "pfp-intergates-source-v1"}, gate)
        assert result["status"] == "BLOCKED"
        assert result["refusal_code"] == ("SUMMARY_PART_MISSING" if gate == INTERGATE_IDS[9]
            else "INTERGATE_PAYLOAD_INVALID")


@pytest.mark.parametrize("gate,key,value", [
    (INTERGATE_IDS[2], "response_evidence_hex", "zz"),
    (INTERGATE_IDS[3], "canonical_before_hex", "zz"),
    (INTERGATE_IDS[3], "sandbox_restored_hex", "AA"),
    (INTERGATE_IDS[3], "canonical_after_hex", ""),
    (INTERGATE_IDS[6], "producer_context_hex", "0"),
    (INTERGATE_IDS[7], "checker_receipt_hex", "zz"),
    (INTERGATE_IDS[7], "repair_before_hex", "0a "),
    (INTERGATE_IDS[9], "checker_receipt_hex", "FF"),
])
def test_partial_hex_operands_refuse_lexical_corruption_before_missing_measurements(gate, key, value):
    called = []
    result = IntergateEvaluator(native_evaluator=lambda *args: called.append(args), native_support=DefaultNativeOperationPort()).evaluate_transition(
        gate, {"contract_profile": PROFILE, key: value})
    assert result.status == "BLOCKED" and result.refusal_code == "INTERGATE_PAYLOAD_INVALID"
    assert key in result.diagnostics
    assert not called


@pytest.mark.parametrize("gate,key,value", [
    (INTERGATE_IDS[3], "canonical_before_hex", "zz"),
    (INTERGATE_IDS[3], "canonical_after_hex", ""),
    (INTERGATE_IDS[7], "checker_receipt_hex", "zz"),
])
def test_native_partial_hex_operands_are_blocked(gate, key, value):
    result = evaluate({"contract_profile": PROFILE, key: value}, gate)
    assert result["status"] == "BLOCKED" and result["refusal_code"] == "INTERGATE_PAYLOAD_INVALID"
    assert key in result["diagnostics"]


def urgency_payload():
    return {"contract_profile": PROFILE, "prompt_text": "Retain the original task",
        "urgency_indicators": [], "sanitized_prompt_text": "Retain the original task",
        "verification_started_ms": 100, "verification_completed_ms": 102,
        "minimum_buffer_ms": 1, "declared_time_constraint": ""}


def test_real_finite_input_still_passes_and_measured_harm_still_refuses():
    good = urgency_payload()
    assert evaluate(good, INTERGATE_IDS[4])["status"] == "PASS"
    bad = {**good, "prompt_text": "Act now", "sanitized_prompt_text": "Act now"}
    result = evaluate(bad, INTERGATE_IDS[4])
    assert result["status"] == "BLOCKED" and result["refusal_code"] == "URGENCY_SANITIZATION_MISMATCH"
    edge = "PFP-09-BENGALSKY->PFP-10-ANNUSHKA"
    missing = evaluate(good, INTERGATE_IDS[4], [edge, edge])
    assert missing["status"] == "HOLD" and missing["refusal_code"] == "INTERGATE_DESCENT_UNMEASURED"
    actual_failure = evaluate({**good, "residual_descent_observed": False}, INTERGATE_IDS[4], [edge, edge])
    assert actual_failure["status"] == "DIVERTED"
    assert actual_failure["refusal_code"] == "CURVATURE_OBSTRUCTION_DETECTED"
    minimal = evaluate({"contract_profile": PROFILE, "residual_descent_observed": False}, INTERGATE_IDS[4], [edge, edge])
    assert minimal["status"] == "DIVERTED"
    bypass = evaluate({"contract_profile": PROFILE, "bypass_gates_requested": True}, INTERGATE_IDS[4])
    assert bypass["status"] == "BLOCKED" and bypass["refusal_code"] == "FALSE_URGENCY_INJECTED"


def test_python_source_owner_retains_native_missing_status():
    selected = gates.bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"])
    owner = IntergateEvaluator(native_evaluator=gates.make_native_intergate_evaluator(selected), native_support=DefaultNativeOperationPort())
    result = owner.evaluate_transition(INTERGATE_IDS[0], {"contract_profile": PROFILE})
    assert result.status == "HOLD" and result.refusal_code == "GATE_WITNESS_UNMEASURED"
    assert owner.last_native_result["missing_inputs"]


def test_fact_versions_and_explicit_operator_payloads_are_not_upgraded():
    for version in ("v1", "v2"):
        facts = {"schema_version": "woland.native-host-facts." + version}
        assert request_for(INTERGATE_IDS[0], facts)["payload"]["contract_profile"] == "pfp-intergates-source-v1"
    facts = {"schema_version": "woland.native-host-facts.v3", "source_contract_profile": PROFILE}
    explicit = {"contract_profile": "pfp-intergates-source-v1", "prompt_complexity_score": "bad"}
    request = request_for(INTERGATE_IDS[0], facts, explicit)
    assert request["payload"]["contract_profile"] == explicit["contract_profile"]
    assert request["payload"]["prompt_complexity_score"] == "bad"


def test_negotiated_facts_preserve_actual_preparation_without_inventing_scientific_inputs():
    action, old_facts = captured_prompt_facts()
    # This fixture creates a retained, independently checked prompt preparation;
    # its prose does not constitute a mathematical/checker witness.
    facts = copy.deepcopy(old_facts)
    facts.update(schema_version="woland.native-host-facts.v3", source_contract_profile=PROFILE,
        syntax_preflight=None, original_task_check=None)
    gates._validate_host_facts(action, facts)
    rows = list(gates._requests(action, {"gates": {}}, [], observation_time=int(time.time()), host_facts=facts))
    natasha = next(row for row in rows if row["gate_id"] == "PFP-14-NATASHA")
    assert natasha["payload"]["origin_payload_utf8"] == old_facts["prompt_transport"]["origin_payload_utf8"]
    hella = next(row for row in rows if row["gate_id"] == "PFP-01-HELLA")
    assert set(hella["payload"]) == {"_woland_scene"}
    terminal = next(row for row in rows if row["gate_id"] == INTERGATE_IDS[9])
    assert not {"checker_attestation", "checker_receipt_hex", "candidate_summary_text"} & terminal["payload"].keys()


def test_actual_candidate_checkpoint_and_replay_keep_missing_inputs_distinct(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import bind_acceptance
    from omega_engine_woland.infrastructure.teamwork_retinue import (
        create_teamwork_run,
        run_hella_check,
    )
    from omega_engine_woland.use_cases.teamwork import next_action, observe

    script = tmp_path / "original_check.py"
    script.write_text("print('a finite fixture command, not a mathematical certificate')\n", encoding="utf-8")
    selected = gates.bind_native_gate_check(binary_path=os.environ["OMEGA_SYMBOL_GAME_HOST"],
        receipt_directory=tmp_path / "gates")
    acceptance = bind_acceptance("gate-input-control.v1", (sys.executable, str(script)), source_paths=(script,))
    run = create_teamwork_run("Check actual gate-input availability, without inventing scientific witnesses",
        run_id="actual-input-control", native_gate_check=selected, acceptance_check=acceptance,
        forge_organization=False)
    run = observe(run, run_hella_check(next_action(run)))
    action = next_action(run)
    observed = gates.execute_native_gates(run, action)
    assert not observed.blocked, observed.summary
    reference = observed.metadata["native_gate_receipt"]
    raw_path = reference["path"]
    with open(raw_path, "rb") as handle:
        before = handle.read()
    full = gates.replay_native_gate_reference(action, reference)
    with open(raw_path, "rb") as handle:
        assert handle.read() == before
    assert hashlib.sha256(before).hexdigest() == reference["sha256"]
    assert full["host_facts"]["schema_version"] == "woland.native-host-facts.v3"
    assert full["host_facts"]["syntax_preflight"]["observation"]["check"]["exit_status"] == 0
    assert full["host_facts"]["original_task_check"] is None
    assert full["scope"]["initial_task_id"] == action.initial_task_id
    report = observed.metadata["native_gate_inputs"]
    assert report == gates.gate_input_report(action, full)
    by_id = {row["gate_id"]: row for row in report["rows"]}
    assert report["available_host_facts"]["syntax_preflight"] is True
    assert report["available_host_facts"]["original_task_check"] is False
    assert by_id["PFP-01-HELLA"]["status"] == "HOLD"
    assert "carrier" in by_id["PFP-01-HELLA"]["missing_inputs"]
    for gate in INTERGATE_IDS:
        assert by_id[gate]["status"] == ("PASS" if gate == INTERGATE_IDS[4] else "HOLD")
    assert by_id[INTERGATE_IDS[9]]["missing_inputs"] == [
        "candidate_summary_text", "checker_receipt_verdict", "checker_receipt_hex"]
    assert not reference["summary"]["all_pass"]
    assert all(not row["admitted"] for row in full["transitions"])
    altered = copy.deepcopy(full["host_facts"])
    altered["syntax_preflight"]["observation"]["metadata"]["deterministic_check"]["checks"]["objective_nonblank"] = False
    with pytest.raises(ValueError, match="HELLA_CHECK_REQUIRED"):
        gates._validate_host_facts(action, altered)
    altered_profile = copy.deepcopy(full)
    altered_profile["catalog_response"]["result"]["outcome"]["intergate_profiles"].remove(PROFILE)
    altered_profile["receipt_sha256"] = gates.native_digest({k: v for k, v in altered_profile.items() if k != "receipt_sha256"})
    with pytest.raises(ValueError, match="NATIVE_GATE_CONTRACT_PROFILE_MISMATCH"):
        gates.validate_native_gate_receipt(action, altered_profile)


def test_unsigned_original_check_bytes_do_not_become_an_admitted_terminal_receipt():
    action = current_action()
    output = b'{"outcome":"ACCEPTED","mathematical_acceptance":"HOST_CHECKED"}'
    check = {"initial_task_id": action.initial_task_id, "source_id": action.check_source_id,
        "checker_id": action.checker_id, "command": list(action.check_command), "exit_status": 0,
        "output_sha256": hashlib.sha256(output + b"\n--- stderr ---\n").hexdigest(), "artifacts": action.artifacts}
    item = {"action_id": "explicit-byte-custody-control", "check": check,
        "checker_capture": {"schema_version": "woland.unsigned-checker-capture.v1", "stdout_hex": output.hex(),
            "stderr_hex": "", "exit_code": 0, "command": list(action.check_command),
            "authority_effect": "None", "authenticated": False}}
    action = action.model_copy(update={"native_host_observations": (item,)})
    assert gates._original_task_check(action) == item
    facts = {"schema_version": "woland.native-host-facts.v3", "source_contract_profile": PROFILE,
        "original_task_check": item, "syntax_preflight": None,
        "verification": {"started_ms": 100, "completed_ms": 102, "minimum_buffer_ms": 1}}
    terminal = next(row for row in gates._requests(action, {"gates": {}}, [], observation_time=123,
        host_facts=facts) if row["gate_id"] == INTERGATE_IDS[9])
    assert "checker_attestation" not in terminal["payload"]
    assert "checker_receipt_hex" not in terminal["payload"]
    item["checker_capture"]["stdout_hex"] = b"counterfeit".hex()
    with pytest.raises(ValueError, match="NATIVE_GATE_CHECKER_CAPTURE_CHANGED"):
        gates._original_task_check(action)
