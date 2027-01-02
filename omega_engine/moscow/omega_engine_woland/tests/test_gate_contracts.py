"""Strict new gate wires leave historical refusal readers and native truth intact."""

import copy
import hashlib
import json
import os
import time
from pathlib import Path

import pytest
from pydantic import ValidationError

from omega_engine_woland.domain.contracts.gate_contracts import (
    TYPED_GATE_CONTRACT_VERSION,
    typed_gate_contract_schema,
    validate_typed_gate_request,
    validate_typed_gate_receipt,
)
from omega_engine_woland.domain.native_gate_check import PRIMARY_GATE_IDS, NativePrimaryGateReceipt


def request(gate=12, payload=None):
    return {"operation": "gate_evaluate", "gate_id": PRIMARY_GATE_IDS[gate - 1],
            "payload": {} if payload is None else payload, "history_edges": []}


def receipt(gate=12, witness=None, status="PASS", **extras):
    return {"schema": "woland.pfp.gate-receipt.v1", "gate_id": PRIMARY_GATE_IDS[gate - 1],
            "status": status, "refusal_code": None if status == "PASS" else "GATE_WITNESS_UNMEASURED",
            "diagnostics": "Finite supplied witness", "witness": witness,
            "input_sha256": "sha256:" + "a" * 64,
            "input_digest_profile": "python-sorted-spaced-ascii-json-v1",
            "specification_sha256": "sha256:" + "b" * 64,
            "authority_effect": "None", "can_authorize": False,
            "observation_authentication": "owning_host_ports", "general_theorem_verified": False,
            "diagnostic_only": True, "scope": "finite supplied-witness replay", **extras}


@pytest.mark.parametrize("gate", range(1, 23))
def test_all_primary_missing_evidence_roundtrips_without_inventing_defaults(gate):
    raw = request(gate)
    parsed = validate_typed_gate_request(raw)
    assert parsed.model_dump(mode="json", by_alias=True, exclude_unset=True) == raw
    raw_receipt = receipt(gate, status="HOLD")
    parsed_receipt = validate_typed_gate_receipt(raw_receipt)
    assert parsed_receipt.model_dump(mode="json", by_alias=True, exclude_unset=True) == raw_receipt


def test_contract_exports_all_22_discriminated_schemas():
    schema = typed_gate_contract_schema()
    assert schema["schema_version"] == TYPED_GATE_CONTRACT_VERSION
    for name in ("request", "receipt"):
        assert set(schema[name]["discriminator"]["mapping"]) == set(PRIMARY_GATE_IDS)


@pytest.mark.parametrize("gate,payload", [
    (1, {"is_admitted": 1}), (3, {"round_number": True}), (4, {"vertex_count": 1.0}),
    (5, {"random_seed": "4"}), (6, {"omega": [0.5]}),
    (10, {"perturbations": [{"edge_permutation": [False], "edge_signs": [1], "omega": [0], "d0": [], "d1": []}]}),
    (12, {"pipeline_stage": True}), (18, {"obligations": [{"id": "x"}]}),
    (19, {"chain_entries": [{"record_utf8": "x", "record_sha256": "bad"}]}),
    (22, {"task_pid": "1"}), (12, {"unknown_semantic_field": "ignored?"}),
    (7, {"kernel_profile": 42}), (15, {"process_profile": "future"}),
])
def test_known_malformed_payload_fields_refuse_before_native(gate, payload):
    with pytest.raises(ValidationError):
        validate_typed_gate_request(request(gate, payload))


def test_exact_inputs_preserve_number_and_rational_spelling():
    raw = request(6, {"omega": [1, "2/4", "0"], "phi1": " 2/4 "})
    assert validate_typed_gate_request(raw).model_dump(mode="json", by_alias=True, exclude_unset=True) == raw
    for bad in [True, 1.0, "0.5", "1/0"]:
        with pytest.raises(ValidationError):
            validate_typed_gate_request(request(6, {"omega": [bad]}))


@pytest.mark.parametrize("metric", ["NaN", "Infinity", "1e10001", "0.0junk", "1_0", True, float("nan")])
def test_metric_wire_is_finite_bounded_decimal_or_rational(metric):
    with pytest.raises(ValidationError):
        validate_typed_gate_request(request(4, {"estimated_cost_usd": metric}))


@pytest.mark.parametrize("metric", ["-1/-2", "+1.25e-2", " 1 / 2 ", 0.0, 0, "0.01"])
def test_metric_native_forms_remain_byte_distinct(metric):
    raw = request(4, {"estimated_cost_usd": metric})
    assert validate_typed_gate_request(raw).model_dump(mode="json", by_alias=True, exclude_unset=True) == raw


def test_payload_profile_is_selected_without_adding_wire_discriminant():
    for gate, field, profile in [(7, "kernel_profile", "woland.host-lean.v1"),
                                  (15, "process_profile", "woland.host-process.v1"),
                                  (20, "process_profile", "woland.host-process.v1"),
                                  (22, "resource_profile", "woland.host-job-resources.v1")]:
        raw = request(gate, {field: profile})
        assert validate_typed_gate_request(raw).model_dump(mode="json", by_alias=True, exclude_unset=True) == raw
        with pytest.raises(ValidationError):
            validate_typed_gate_request(request(gate, {field: profile, "candidate_id": "legacy mix"}))


def test_native_historical_malformed_profile_refusal_remains_readable():
    raw = receipt(7, status="REFUSE", kernel_profile=42,
                  refusal_code="KERNEL_PROFILE_UNSUPPORTED", observation_authentication="not_admitted")
    assert NativePrimaryGateReceipt.model_validate(raw).kernel_profile == 42
    with pytest.raises(ValidationError):
        validate_typed_gate_receipt(raw)


@pytest.mark.parametrize("witness", [
    {}, {"upstream_success_preserved": 1}, {"upstream_success_preserved": False},
    {"upstream_success_preserved": True, "extra": "ignored?"},
    {"gamma2": "0", "checked_face_flux": []},
])
def test_success_witness_is_gate_specific_and_strict(witness):
    with pytest.raises(ValidationError):
        validate_typed_gate_receipt(receipt(witness=witness))


def test_missing_measurement_never_becomes_success_or_vice_versa():
    good = receipt(witness={"upstream_success_preserved": True})
    assert validate_typed_gate_receipt(good).witness.upstream_success_preserved is True
    for updates in [{"witness": None}, {"status": "HOLD"}, {"can_authorize": 0},
                    {"refusal_code": "BAD"}, {"general_theorem_verified": True}]:
        with pytest.raises(ValidationError):
            validate_typed_gate_receipt({**good, **updates})


def test_natasha_pool_profile_has_checked_indices_and_no_legacy_duplicates():
    digest = "sha256:" + hashlib.sha256(b"seed").hexdigest()
    payload = {"transport_profile": "woland.pfp-transport-pool.v2", "payload_pool_utf8": ["seed"],
               "origin_payload_index": 0, "payload_index": 0, "snapshot_id": "s",
               "origin_checksum": digest, "payload_checksum": digest,
               "origin_coordinates": ["seed"], "retained_coordinates": ["seed"], "dropped_coordinates": []}
    raw = request(14, payload)
    assert validate_typed_gate_request(raw).model_dump(mode="json", by_alias=True, exclude_unset=True) == raw
    for updates in [{"origin_payload_index": False}, {"payload_index": True}, {"payload_index": 1},
                    {"payload_pool_utf8": ["seed", "seed"]}, {"origin_payload_utf8": "seed"}]:
        with pytest.raises(ValidationError):
            validate_typed_gate_request(request(14, {**payload, **updates}))


def test_typed_exchange_reuses_existing_digest_binding():
    from omega_engine_woland.domain.native_gate_check import validate_typed_primary_outcome
    raw = request(12, {"pipeline_stage": 1, "prior_stage_status": "PASS", "has_mock_injection": False,
                       "skipped_checks": [], "suppressed_errors": []})
    outcome = receipt(witness={"upstream_success_preserved": True})
    outcome["input_sha256"] = "sha256:" + hashlib.sha256(json.dumps(raw["payload"], sort_keys=True).encode()).hexdigest()
    response = {"success": True, "result": {"refusal": None, "outcome": outcome}}
    validate_typed_primary_outcome(raw, response)
    changed = copy.deepcopy(raw)
    changed["payload"]["pipeline_stage"] = 2
    with pytest.raises(ValueError, match="BINDING_MISMATCH"):
        validate_typed_primary_outcome(changed, response)


def sha(text):
    return "sha256:" + hashlib.sha256(text.encode()).hexdigest()


def finite_payloads():
    """Concrete native predicate inputs, not fabricated PASS receipts."""
    complex_ = {"carrier": {"vertices": ["v"], "edges": ["e"], "faces": ["f"]},
                "omega": [0], "d0": [[0]], "d1": [[1]]}
    dual = {**complex_, "alpha": [0], "dual_witness": [0], "ordered_basis": [0],
            "tie_break_certificates": [{"upper": [0], "lower": [0], "prefix": [], "norm_multiplier": 0}]}
    candidate = "finite candidate"
    checked = {"checker_receipt_hex": json.dumps({"verdict": "ACCEPTED", "checker_id": "fixture",
               "candidate_content_sha256": sha(candidate)}).encode().hex(),
               "checker_receipt_verdict": "ACCEPTED", "candidate_content": candidate}
    closed = json.dumps({"obligation_id": "one", "artifact_sha256": sha("artifact"), "status": "CLOSED"})
    chain = json.dumps({"prev_sha256": sha("root")})
    return {
        1: {**complex_, "packet_id": "p", "is_admitted": True, "candidate_content": candidate},
        2: complex_, 3: {"round_number": 1, "residual_history": [2, 1], "lift_requested": False},
        4: {"round_number": 1, "vertex_count": 1, "edge_count": 1, "face_count": 1,
            "estimated_cost_usd": "0.001", "wire_packet_utf8": candidate},
        5: {**complex_, "omega_types": ["int"], "random_seed_declared": True,
            "random_seed": 0, "solver_method": "exact"},
        6: dual,
        8: {"candidate_hash": sha(candidate), "candidate_content": candidate, "prior_scar_ledger": []},
        9: {"candidate_prose": "What it supports: finite. What it does not support: general. "
                                "Narrowest defensible claim: this case. Next test needed: replay.",
            "claim_tier": 1, "receipt_attached": True, "receipt_utf8": "receipt",
            "receipt_sha256": sha("receipt"), "claim_scope": ["finite"], "evidence_scope": ["finite"]},
        10: {**dual, "fuzz_iterations": 1, "perturbations": [{"edge_permutation": [0],
             "edge_signs": [-1], "omega": [0], "d0": [[0]], "d1": [[-1]]}]},
        11: {"agent_state": "ready", "observed_behavior": "bounded", "cycle_count": 1},
        12: {"pipeline_stage": 1, "prior_stage_status": "PASS", "has_mock_injection": False,
             "skipped_checks": [], "suppressed_errors": []},
        13: {**dual, **checked, "packet_id": "p", "phi1": 0, "gamma2": 0, "is_refused": False},
        14: {"snapshot_id": "s", "origin_payload_utf8": candidate, "payload_utf8": candidate,
             "origin_checksum": sha(candidate), "payload_checksum": sha(candidate),
             "origin_coordinates": ["seed"], "retained_coordinates": ["seed"], "dropped_coordinates": []},
        16: {"crisis_severity": "none", "core_state_intact": True, "recovery_attempts": 0,
             "recovery_budget": 1, "core_before_utf8": "core", "core_before_sha256": sha("core"),
             "core_after_utf8": "core", "core_after_sha256": sha("core")},
        17: {"candidate_id": "c", "self_confidence_score": "0.5", "machine_receipt_present": False,
             "detected_circularities": []},
        18: {"task_list_id": "t", "open_obligations_count": 0, "certified_receipts": [sha(closed)],
             "obligations": [{"id": "one", "status": "CLOSED", "dependencies": [], "artifact_utf8": "artifact",
                              "artifact_sha256": sha("artifact"), "receipt_utf8": closed, "receipt_sha256": sha(closed)}]},
        19: {"journal_chain_root": sha("root"), "observed_tip_hash": sha(chain), "citations": ["source"],
             "chain_entries": [{"record_utf8": chain, "record_sha256": sha(chain)}],
             "citation_artifacts": [{"citation_id": "source", "content_utf8": "source", "content_sha256": sha("source")}]},
        21: {**checked, "candidate_id": "c", "detected_defect": "missing scope", "proposed_repair": {"scope": "finite"},
             "invariants_preserved": True, "sibling_invariants_before": {"seed": "same"},
             "sibling_invariants_after": {"seed": "same"}, "original_fences": {"scope": "finite"},
             "repaired_fences": {"scope": "finite"}},
        22: {"task_pid": 1, "elapsed_seconds": "0.01", "timeout_ceiling_seconds": 1,
             "resident_memory_bytes": 1, "memory_limit_bytes": 10},
    }


@pytest.fixture(scope="module")
def gate_host():
    from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
    root = Path(__file__).resolve().parents[2]
    path = Path(os.environ.get("OMEGA_SYMBOL_GAME_HOST", root / ".scratch/woland-geometry/runtime/host.exe"))
    return RustSymbolGameHost(binary=path)


def invoke_gate(host, raw):
    result = host.invoke_runtime_with_file("woland_support", raw, file_action="woland_support_file")
    assert result.is_ok, result
    return result.unwrap()


@pytest.mark.parametrize("gate", sorted(finite_payloads()))
def test_actual_19_payload_predicates_match_their_concrete_success_schemas(gate_host, gate):
    from omega_engine_woland.domain.native_gate_check import validate_typed_primary_outcome
    raw = request(gate, finite_payloads()[gate])
    validate_typed_gate_request(raw)
    response = invoke_gate(gate_host, raw)
    outcome = response["result"]["outcome"]
    assert outcome["status"] == "PASS", outcome
    validate_typed_primary_outcome(raw, response)
    assert validate_typed_gate_receipt(outcome).model_dump(mode="json", by_alias=True, exclude_unset=True) == outcome
    altered = copy.deepcopy(outcome)
    del altered["witness"][next(iter(altered["witness"]))]
    with pytest.raises(ValidationError):
        validate_typed_gate_receipt(altered)


@pytest.mark.parametrize("gate", [15, 20])
def test_actual_signed_process_request_and_witness_match_typed_shapes(tmp_path, gate_host, gate):
    from omega_engine_woland.tests.test_teamwork_process_observation import observed_action
    from omega_engine_woland.infrastructure.teamwork_process_observation import process_gate_payload
    from omega_engine_woland.domain.native_gate_check import validate_typed_primary_outcome
    _, _, action = observed_action(tmp_path)
    raw = request(gate, process_gate_payload(action, PRIMARY_GATE_IDS[gate - 1], now=int(time.time())))
    parsed = validate_typed_gate_request(raw)
    assert parsed.model_dump(mode="json", by_alias=True, exclude_unset=True) == raw
    response = invoke_gate(gate_host, raw)
    assert response["result"]["outcome"]["status"] == "PASS", response
    validate_typed_primary_outcome(raw, response)
    malformed = copy.deepcopy(raw)
    record = json.loads(bytes.fromhex(malformed["payload"]["process_observation"]["record_hex"]))
    record["exit_code"] = False
    malformed["payload"]["process_observation"]["record_hex"] = json.dumps(record).encode().hex()
    with pytest.raises(ValidationError):
        validate_typed_gate_request(malformed)
    # Typed shape is deliberately not a signature verifier; native replay rejects forgery.
    forged = copy.deepcopy(raw)
    forged["payload"]["process_observation"]["signed"]["attestation"]["signature_hex"] = "00" * 64
    validate_typed_gate_request(forged)
    refused = invoke_gate(gate_host, forged)
    assert refused["result"]["outcome"]["status"] == "REFUSE"
    assert refused["result"]["outcome"]["refusal_code"] == "EIS_AUTH_BAD_SIGNATURE"
    validate_typed_primary_outcome(forged, refused)


def test_kernel_witness_shape_has_explicit_audit_and_no_authority():
    # Schema fixture only; the existing authenticated_kernel_gate native target
    # independently replays captured Lean outputs. This is not a fabricated run.
    witness = {"kernel_profile": "woland.host-lean.v1", "record_sha256": sha("record"),
        "run_id": "r", "task_id": "t", "action_id": "a", "candidate_sha256": sha("candidate"), "checker_id": "c",
        "audit": {"required_declarations": [["theorem_name", "True"]], "axiom_policy": [],
                  "axioms": {"judge_check_1": []}, "proof_artifact_sha256": sha("proof"),
                  "lean_source_sha256": sha("proof"), "toolchain_pin": "leanprover/lean4:v4.34.0",
                  "lake_binary_sha256": sha("lake"), "completed_processes": 3},
        "sandbox_verified": False, "general_theorem_verified": False}
    raw = receipt(7, witness, kernel_profile="woland.host-lean.v1",
                  observation_authentication="configured_owning_host_signature")
    assert validate_typed_gate_receipt(raw).model_dump(mode="json", by_alias=True, exclude_unset=True) == raw
    for change in [{"completed_processes": True}, {"axioms": ["propext"]}, {"unexpected": 0}]:
        broken = copy.deepcopy(raw)
        broken["witness"]["audit"].update(change)
        with pytest.raises(ValidationError):
            validate_typed_gate_receipt(broken)


def test_pool_witness_cannot_be_replaced_by_a_legacy_success():
    from omega_engine_woland.domain.native_gate_check import validate_typed_primary_outcome
    payload = {"transport_profile": "woland.pfp-transport-pool.v2", "payload_pool_utf8": ["seed"],
               "origin_payload_index": 0, "payload_index": 0, "snapshot_id": "s",
               "origin_checksum": sha("seed"), "payload_checksum": sha("seed"),
               "origin_coordinates": ["seed"], "retained_coordinates": ["seed"], "dropped_coordinates": []}
    raw = request(14, payload)
    witness = {"lossless_bytes_verified": True, "coordinates_verified": 1,
               "transport_profile": "woland.pfp-transport-pool.v2"}
    outcome = receipt(14, witness, input_sha256=sha(json.dumps(payload, sort_keys=True)))
    response = {"success": True, "result": {"refusal": None, "outcome": outcome}}
    validate_typed_primary_outcome(raw, response)
    del witness["transport_profile"]
    with pytest.raises(ValueError, match="PROFILE_MISMATCH"):
        validate_typed_primary_outcome(raw, response)


def test_pool_cannot_retain_an_unreferenced_extra_payload():
    with pytest.raises(ValidationError):
        validate_typed_gate_request(request(14, {"transport_profile": "woland.pfp-transport-pool.v2",
            "payload_pool_utf8": ["seed", "unreferenced"], "origin_payload_index": 0, "payload_index": 0}))


def test_resource_profile_uses_typed_measurements_and_matching_witness(gate_host):
    from omega_engine_woland.domain.native_gate_check import validate_typed_primary_outcome
    context = {"run_id": "r", "task_id": "t", "source_digest": "source", "checker_id": "c",
               "candidate_sha256": "candidate", "configuration": {"timeout_ms": 100, "memory_limit_bytes": 1000}}
    observation = {"context": context, "action_id": "a", "failure_code": None,
        "native_outcome": "Completed", "native_result_sha256": "a" * 64,
        "measurements": {"task_pid": 3, "elapsed_ms": 10, "memory_metric": "windows_job_peak_committed_bytes",
                         "memory_bytes": 500, "measurement_error": None, "isolation_applied": True}}
    raw = request(22, {"resource_profile": "woland.host-job-resources.v1",
                       "resource_expected": context, "resource_observation": observation})
    validate_typed_gate_request(raw)
    response = invoke_gate(gate_host, raw)
    assert response["result"]["outcome"]["status"] == "PASS", response
    validate_typed_primary_outcome(raw, response)
    response["result"]["outcome"]["witness"] = {"observed_resources_within_envelope": True,
                                                "process_termination_owner": "host_process_port"}
    with pytest.raises(ValidationError, match="WITNESS_PROFILE_MISMATCH"):
        validate_typed_gate_receipt(response["result"]["outcome"])
    for field in ("task_pid", "elapsed_ms", "memory_bytes"):
        bad = copy.deepcopy(raw)
        bad["payload"]["resource_observation"]["measurements"][field] = True
        with pytest.raises(ValidationError):
            validate_typed_gate_request(bad)


def test_nested_kernel_record_is_typed_without_reserializing_signed_bytes():
    # A syntax-only fixture with a deliberately invalid signature. Existing
    # native tests own signed execution verification; syntax must not claim it.
    context = {"run_id": "r", "task_id": "t", "action_id": "a", "source_digest": sha("source"),
        "candidate_sha256": sha("candidate"), "proof_artifact_path": "/proof.lean", "proof_artifact_sha256": sha("proof"),
        "checker_id": "checker", "required_declarations": [["proof", "True"]], "axiom_policy": [],
        "toolchain_pin": "leanprover/lean4:v4.34.0", "lake_binary_path": "/lake", "lake_binary_sha256": sha("lake")}
    process = {"label": "build", "argv": ["/lake", "build"], "cwd": "/package", "exit_code": 0,
        "stdout_hex": "", "stdout_sha256": sha(""), "stderr_hex": "", "stderr_sha256": sha(""),
        "started_at_ms": 1, "completed_at_ms": 2, "direct_child_completed": True, "shell": False}
    lake = {"schema_version": "omega.woland.lake-check.v2", "authority_effect": "None", "run_key": "r",
        "candidate_id": "a", "candidate_content_sha256": sha("proof"), "candidate_content_hex": "proof".encode().hex(),
        "lean_source_sha256": sha("proof"), "lean_source_hex": "proof".encode().hex(), "extraction_profile": "raw-lean-v1",
        "objective_sha256": sha("objective"), "checker_id": "checker", "toolchain_pin": context["toolchain_pin"],
        "lake_binary_path": "/lake", "lake_binary_sha256": sha("lake"), "required_declarations": context["required_declarations"],
        "axiom_policy": [], "package_manifest": [["proof.lean", sha("proof")]], "harness_source_hex": "00",
        "harness_source_sha256": sha("harness"), "processes": [process],
        "lean_receipt": {"status": "PASS", "build_success": True, "harness_elaborated": True,
                         "refusal_code": None, "axioms": [["judge_check_1", []]]},
        "verdict": "ACCEPTED", "reason": "schema fixture only"}
    record = {"schema_version": "woland.host-lean.v1", "context": context,
              "lake_receipt_hex": json.dumps(lake, indent=2).encode().hex(), "observer_source_digest": sha("observer"),
              "authority_effect": "None"}
    raw_record = json.dumps(record, indent=2)
    evidence = json.dumps({"schema_version": "omega.eis.observed-evidence.v1", "observer_id": "host",
        "run_id": "r", "subject_digest": sha(raw_record), "source_digest": sha("observer"), "outcome": "KERNEL_VERIFICATION_OBSERVED"})
    statement = {"schema_version": "omega.eis.signed-attestation.v1", "trust_domain": "fixture", "purpose": "observation",
        "issuer": "host", "key_id": "key", "event_id": "e", "binding": {"spec_id": PRIMARY_GATE_IDS[6],
        "scope": "woland.host-lean.v1", "rule_digest": sha("rule"), "source_digest": sha("source"),
        "subject_digest": sha(raw_record), "context_digest": sha("context")}, "issued_at": 1, "expires_at": 2,
        "outcome": "KERNEL_VERIFICATION_OBSERVED", "previous_event": None, "evidence_digest": sha(evidence), "signature_hex": "00" * 64}
    payload = {"kernel_profile": "woland.host-lean.v1", "kernel_observation": {"record_hex": raw_record.encode().hex(),
               "signed": {"attestation": statement, "evidence_hex": evidence.encode().hex()}},
               "kernel_expected": context, "now": 1, "kernel_trust_policy": {
                   "schema_version": "omega.eis.trust-policy.v1", "trust_domain": "fixture", "keys": []}}
    raw = request(7, payload)
    assert validate_typed_gate_request(raw).model_dump(mode="json", by_alias=True, exclude_unset=True) == raw
    for change in [{"exit_code": True}, {"direct_child_completed": 1}, {"unexpected": "ignored?"}]:
        bad = copy.deepcopy(raw)
        lake_bad = copy.deepcopy(lake)
        lake_bad["processes"][0].update(change)
        record_bad = {**record, "lake_receipt_hex": json.dumps(lake_bad).encode().hex()}
        bad["payload"]["kernel_observation"]["record_hex"] = json.dumps(record_bad).encode().hex()
        with pytest.raises(ValidationError):
            validate_typed_gate_request(bad)
    duplicate = copy.deepcopy(raw)
    duplicate["payload"]["kernel_observation"]["record_hex"] = (raw_record[:-1] + ',"authority_effect":"None"}').encode().hex()
    with pytest.raises(ValidationError):
        validate_typed_gate_request(duplicate)
