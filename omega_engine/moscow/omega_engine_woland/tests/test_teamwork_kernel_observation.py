"""Actual kernel observations use explicit synthetic operator trust, never personas."""
import hashlib
import json
import os
import time
from pathlib import Path

import pytest

from omega_engine_woland.domain.native_gate_check import NativeGateCheck
from omega_engine_woland.infrastructure.teamwork_intelligence_host import _execute_recheck
from omega_engine_woland.tests.test_teamwork_process_observation import (
    checker_action, native, observer_config,
)

MASTER = "PFP-07-THE-MASTER"


def configured_action(tmp_path, *, proof="theorem observed_truth : True := by trivial\n",
                      statement="True"):
    from omega_engine_woland.domain.native_gate_check import KernelCheckConfig
    from omega_engine_woland.infrastructure.lake_candidate_checker import DEFAULT_LAKE_PATH
    from omega_engine_woland.infrastructure.teamwork_kernel_observation import (
        KERNEL_PROFILE, observer_source_digest,
    )

    action = checker_action(tmp_path)
    source = tmp_path / "Proof.lean"
    source.write_bytes(proof.encode("utf-8"))
    observer = observer_config(tmp_path)
    policy_path = Path(observer.policy_path)
    policy = json.loads(policy_path.read_bytes())
    policy["keys"][0].update(scopes=[KERNEL_PROFILE], observer_source_digest=observer_source_digest())
    policy_path.write_text(json.dumps(policy))
    observer = observer.model_copy(update={"policy_sha256": hashlib.sha256(policy_path.read_bytes()).hexdigest(),
        "observer_source_digest": observer_source_digest()})
    lake = Path(os.environ.get("WOLAND_TEST_LAKE_BINARY", DEFAULT_LAKE_PATH))
    config = KernelCheckConfig(proof_artifact_path=str(source), lake_binary_path=str(lake),
        lake_binary_sha256=hashlib.sha256(lake.read_bytes()).hexdigest(),
        toolchain_pin=os.environ.get("WOLAND_TEST_LEAN_TOOLCHAIN", "leanprover/lean4:v4.34.1"),
        required_declarations=[["observed_truth", statement]],
        axiom_policy=["propext", "Quot.sound"], observer=observer)
    return action.model_copy(update={"native_gate_check": NativeGateCheck(kernel_check=config),
        "artifacts": {**action.artifacts, str(source): hashlib.sha256(source.read_bytes()).hexdigest()}})


def projected(action, result, *prior):
    retained = {"check": result.check.model_dump(mode="json") if result.check else None,
        "action_id": result.action_id, **{key: value for key, value in result.metadata.items()
            if key in ("kernel_observations", "kernel_capture")}}
    return action.model_copy(update={"kind": "native_gates", "action_id": "native-after-kernel",
        "native_host_observations": (*prior, retained)})


def master(action, *, replay=False, now=None):
    from omega_engine_woland.infrastructure.teamwork_kernel_observation import kernel_gate_payload

    payload = kernel_gate_payload(action, now=int(time.time()) if now is None else now, replay=replay)
    return payload, native({"operation": "gate_evaluate", "gate_id": MASTER,
                           "payload": payload, "history_edges": []})


def test_kernel_config_is_explicit_and_absent_wire_stays_legacy():
    from omega_engine_woland.domain.native_gate_check import KernelCheckConfig

    assert "kernel_check" not in NativeGateCheck().model_dump(mode="json")
    with pytest.raises(ValueError):
        KernelCheckConfig.model_validate({"proof_artifact_path": "candidate.lean"})


def test_model_receives_only_selected_public_proof_obligations(tmp_path):
    from omega_engine_woland.use_cases.teamwork_pfp import prepare_teamwork_turn

    action = configured_action(tmp_path).model_copy(update={"kind": "build",
        "workflow_version": "omega.woland.teamwork.v4", "communication": "pfp", "role_id": "jeremy"})
    config = action.native_gate_check.kernel_check
    turn = prepare_teamwork_turn(action)
    context = json.loads(turn.prompt.user)["input"]["context"]
    assert context["kernel_obligation"] == {key: config.model_dump(mode="json")[key] for key in
        ("proof_artifact_path", "required_declarations", "axiom_policy", "toolchain_pin")}
    assert set(context["native_gate_check"]) == {"binding_sha256", "policy", "binary_sha256"}
    for private in (config.observer.private_key_path, config.observer.private_key_sha256,
                    config.observer.policy_path, config.lake_binary_path):
        assert private not in turn.prompt.user
    absent = action.model_copy(update={"native_gate_check": NativeGateCheck()})
    explicit_none = action.model_copy(update={"native_gate_check": NativeGateCheck(kernel_check=None)})
    old = prepare_teamwork_turn(absent)
    assert "kernel_obligation" not in json.loads(old.prompt.user)["input"]["context"]
    assert old.prompt.user == prepare_teamwork_turn(explicit_none).prompt.user


def test_kernel_configuration_cannot_treat_prose_as_declared_proof(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_kernel_observation import _context
    action = checker_action(tmp_path)
    with pytest.raises(ValueError, match="KERNEL_CHECK_REQUIRED"):
        _context(action)


def test_unbound_proof_never_invokes_lake_or_changes_original_check(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure.lake_candidate_checker import LakeLiveCandidateChecker

    action = configured_action(tmp_path)
    action = action.model_copy(update={"artifacts": {}})
    monkeypatch.setattr(LakeLiveCandidateChecker, "check_candidate",
        lambda *args, **kwargs: pytest.fail("unbound proof was compiled"))
    result = _execute_recheck(action)
    assert result.check.exit_status == 0
    assert result.metadata["kernel_capture"]["reason"] == "KERNEL_PROOF_ARTIFACT_UNBOUND"
    assert "kernel_observations" not in result.metadata


def test_kernel_unavailable_retains_original_result_without_signed_success(tmp_path, monkeypatch):
    from omega_engine_operations.domain.rop.result import Err, Refusal
    from omega_engine_woland.infrastructure.lake_candidate_checker import LakeLiveCandidateChecker

    action = configured_action(tmp_path)
    partial = json.dumps({"schema_version": "omega.woland.lake-check.v2", "verdict": "NOT_MEASURED"}).encode().hex()
    monkeypatch.setattr(LakeLiveCandidateChecker, "check_candidate", lambda *args, **kwargs:
        Err(Refusal(code="LEAN_TOOLCHAIN_UNAVAILABLE", message="Fixture operator tool is unavailable",
            details=(("lake_receipt_hex", partial),))))
    result = _execute_recheck(action)
    assert result.check.exit_status == 0
    assert result.metadata["kernel_capture"]["failure_code"] == "LEAN_TOOLCHAIN_UNAVAILABLE"
    assert result.metadata["kernel_capture"]["lake_receipt_hex"] == partial
    assert "kernel_observations" not in result.metadata


def test_original_checker_drift_keeps_returned_bytes_and_stops_kernel(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure import teamwork_intelligence_host as host
    from omega_engine_woland.infrastructure.lake_candidate_checker import LakeLiveCandidateChecker

    action = configured_action(tmp_path)
    run = host.subprocess.run

    def returned_then_drift(*args, **kwargs):
        result = run(*args, **kwargs)
        Path(action.native_gate_check.kernel_check.proof_artifact_path).write_text("changed proof")
        return result

    monkeypatch.setattr(host.subprocess, "run", returned_then_drift)
    monkeypatch.setattr(LakeLiveCandidateChecker, "check_candidate", lambda *a, **k: pytest.fail("compiled after drift"))
    result = _execute_recheck(action)
    assert result.blocked and result.check is None
    capture = result.metadata["kernel_capture"]["original_check"]
    assert capture["exit_code"] == 0
    assert bytes.fromhex(capture["stdout_hex"]) == b"actual\xffstdout"
    assert bytes.fromhex(capture["stderr_hex"]) == b"actual\xfestderr"
    assert "kernel_observations" not in result.metadata


def test_real_selected_proof_signed_then_native_master_accepts_exact_scope(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_native_gates import _requests

    action = configured_action(tmp_path)
    result = _execute_recheck(action)
    assert result.check.exit_status == 0
    assert "kernel_observations" in result.metadata, result.metadata
    gate = projected(action, result)
    now = int(time.time())
    payload, checked = master(gate, now=now)
    record = json.loads(bytes.fromhex(payload["kernel_observation"]["record_hex"]))
    receipt = json.loads(bytes.fromhex(record["lake_receipt_hex"]))
    config = action.native_gate_check.kernel_check
    assert receipt["candidate_content_hex"] == Path(config.proof_artifact_path).read_bytes().hex()
    assert receipt["candidate_content_sha256"] == record["context"]["proof_artifact_sha256"]
    assert receipt["candidate_id"] == action.action_id
    assert record["context"]["candidate_sha256"] != record["context"]["proof_artifact_sha256"]
    assert checked["refusal"] is None and checked["outcome"]["status"] == "PASS", checked
    assert checked["outcome"]["can_authorize"] is False
    requests = list(_requests(gate, {"gates": {MASTER: {"kernel_observation": {"forged": True},
        "kernel_expected": {}, "now": 0}}}, [], observation_time=now))
    actual = next(item for item in requests if item["gate_id"] == MASTER)["payload"]
    assert all(actual[key] == value for key, value in payload.items())
    assert b"PRIVATE KEY" not in result.model_dump_json().encode()


@pytest.mark.parametrize(("proof", "statement"), [
    ("theorem observed_truth : True := by trivial\n", "False"),
    ("theorem observed_truth : True := by sorry\n", "True"),
])
def test_wrong_statement_or_sorry_never_becomes_master_pass(tmp_path, proof, statement):
    action = configured_action(tmp_path, proof=proof, statement=statement)
    result = _execute_recheck(action)
    assert result.check.exit_status == 0  # Original software checker is independent.
    _, checked = master(projected(action, result))
    assert checked["outcome"]["status"] == "REFUSE", checked


def test_completed_failed_build_prefix_is_a_bound_certificate_attempt_not_unmeasured(tmp_path):
    action = configured_action(tmp_path, proof="theorem observed_truth : True := by\n  exact False.elim (by trivial)\n")
    result = _execute_recheck(action)
    assert result.check.exit_status == 0  # The original software check is independent.
    payload, checked = master(projected(action, result))
    record = json.loads(bytes.fromhex(payload["kernel_observation"]["record_hex"]))
    receipt = json.loads(bytes.fromhex(record["lake_receipt_hex"]))
    assert receipt["verdict"] == "REJECTED" and receipt["lean_receipt"] is not None
    assert [item["label"] for item in receipt["processes"]] == ["toolchain", "build"]
    assert receipt["processes"][0]["exit_code"] == 0 and receipt["processes"][1]["exit_code"] != 0
    assert checked["outcome"]["status"] == "REFUSE"
    assert checked["outcome"]["refusal_code"] == "KERNEL_EXECUTION_FAILED", checked


def test_actual_capture_rejects_transplant_forgery_and_newer_unsigned_attempt(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_kernel_observation import kernel_gate_payload

    action = configured_action(tmp_path)
    result = _execute_recheck(action)
    gate = projected(action, result)
    with pytest.raises(ValueError, match="KERNEL_OBSERVATION_BINDING_MISMATCH"):
        kernel_gate_payload(gate.model_copy(update={"candidate": "Different current proposal"}), now=int(time.time()))
    payload = kernel_gate_payload(gate, now=int(time.time()))
    payload["kernel_observation"] = json.loads(json.dumps(payload["kernel_observation"]))
    payload["kernel_observation"]["signed"]["attestation"]["signature_hex"] = "00" * 64
    forged = native({"operation": "gate_evaluate", "gate_id": MASTER, "payload": payload, "history_edges": []})
    assert forged["outcome"]["status"] == "REFUSE"
    latest = {"action_id": "later-unsigned", "check": result.check.model_dump(mode="json")}
    gate = gate.model_copy(update={"native_host_observations": (*gate.native_host_observations, latest)})
    payload, held = master(gate)
    assert "kernel_observation" not in payload and held["outcome"]["status"] == "HOLD"


def test_readonly_kernel_replay_uses_recorded_basis_without_private_key_or_lean(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure import teamwork_kernel_observation as owner
    from omega_engine_woland.infrastructure.lake_candidate_checker import LakeLiveCandidateChecker
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
        bind_acceptance, bind_episode_admission, execute_host_action,
    )
    from omega_engine_woland.infrastructure.teamwork_native_gates import (
        bind_native_gate_check, execute_native_gates, replay_native_gate_reference,
    )
    from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run, run_hella_check
    from omega_engine_woland.tests.teamwork_support import role_observation
    from omega_engine_woland.use_cases.teamwork import next_action, observe

    basis = configured_action(tmp_path)
    config = basis.native_gate_check.kernel_check
    acceptance = bind_acceptance(basis.checker_id, basis.check_command,
        source_paths=tuple(basis.check_source_paths))
    selection = bind_native_gate_check(binary_path=Path(os.environ["OMEGA_SYMBOL_GAME_HOST"]),
        kernel_check=config, receipt_directory=tmp_path / "native")
    run = create_teamwork_run(basis.objective, run_id=basis.run_id, acceptance_check=acceptance,
        native_gate_check=selection)
    run = run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")})
    while (action := next_action(run)).phase != "native_post":
        if action.communication == "deterministic":
            result = run_hella_check(action)
        elif action.communication == "host":
            result = execute_host_action(run, action)
        else:
            result = role_observation(action, content=basis.candidate if action.kind == "build" else "Fixture review",
                artifacts=basis.artifacts if action.kind == "build" else None)
        run = observe(run, result)
    result = execute_native_gates(run, action)
    assert not result.blocked, result.summary
    reference = result.metadata["native_gate_receipt"]
    assert reference["summary"]["outcomes"][MASTER] == "PASS"
    assert any("kernel_observations" in item for item in action.native_host_observations)
    Path(config.observer.private_key_path).unlink()
    monkeypatch.setattr(owner, "observer_source_digest", lambda: "sha256:" + "f" * 64)
    monkeypatch.setattr(owner, "_lake", lambda *args: pytest.fail("replay read current Lake"))
    monkeypatch.setattr(LakeLiveCandidateChecker, "check_candidate", lambda *a, **k: pytest.fail("replayed Lean"))
    full = replay_native_gate_reference(action, reference)
    outcomes = {row["gate_id"]: row["response"]["result"]["outcome"]["status"] for row in full["results"]}
    assert outcomes[MASTER] == "PASS"


def test_post_lake_policy_drift_retains_receipt_and_prevents_old_success(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure.lake_candidate_checker import LakeLiveCandidateChecker

    action = configured_action(tmp_path)
    previous = _execute_recheck(action)
    gate = projected(action, previous)
    policy = Path(action.native_gate_check.kernel_check.observer.policy_path)
    original = policy.read_bytes()
    check = LakeLiveCandidateChecker.check_candidate

    def checked_then_drift(*args, **kwargs):
        result = check(*args, **kwargs)
        policy.write_text("{}")
        return result

    monkeypatch.setattr(LakeLiveCandidateChecker, "check_candidate", checked_then_drift)
    current = action.model_copy(update={"action_id": "second-actual-kernel-check"})
    failed = _execute_recheck(current)
    assert failed.check.exit_status == 0
    capture = failed.metadata["kernel_capture"]
    assert capture["lake_receipt_hex"] and capture["reason"] == "PROCESS_OBSERVER_FILE_CHANGED"
    assert "kernel_observations" not in failed.metadata
    policy.write_bytes(original)
    payload, held = master(projected(current, failed, *gate.native_host_observations))
    assert "kernel_observation" not in payload and held["outcome"]["status"] == "HOLD"
