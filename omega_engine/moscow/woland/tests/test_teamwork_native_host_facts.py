"""Actual native receipt controls; synthetic role fixtures are not model trials."""

import base64
import copy
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.teamwork_intelligence_host import bind_acceptance
from omega_engine_woland.infrastructure.teamwork_native_gates import (
    _host_facts,
    _requests,
    _resolve,
    _validate_host_facts,
    bind_native_gate_check,
    execute_native_gates,
    replay_native_gate_reference,
)
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run, run_hella_check
from omega_engine_woland.tests.teamwork_support import role_observation
from omega_engine_woland.use_cases.teamwork import next_action, observe

ROOT = next(parent for parent in Path(__file__).resolve().parents if (parent / ".git").exists())
BINARY = Path(os.environ.get("OMEGA_SYMBOL_GAME_HOST", str(ROOT / "target/potato_tomato_native/debug/omega_symbol_game.exe")))
URGENCY = "PFP-IG-05-FALSE-URGENCY-DESENSITIZATION"


@pytest.fixture(autouse=True)
def writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def run_for(tmp_path, *, objective="Define a potato as a homological object.", source=None, checker_body=None):
    checker = tmp_path / "checker.py"
    checker.write_text(checker_body or "raise SystemExit(0)\n")
    selected = bind_native_gate_check(binary_path=BINARY, source_paths=(source,) if source else (),
                                      receipt_directory=tmp_path / "native")
    return create_teamwork_run(objective, acceptance_check=bind_acceptance("host-facts.fixture",
        (sys.executable, str(checker)), source_paths=(checker,)), native_gate_check=selected)


def test_bound_source_selector_preserves_values_and_rejects_foreign_or_changed_sources(tmp_path):
    source = tmp_path / "rewrite.json"
    source.write_text(json.dumps({"native_intergate_witness": {"canonical_before_hex": "706f7461746f",
        "sandbox_boundary_active": True}}))
    action = next_action(run_for(tmp_path, source=source))
    operand = {"$source_json": {"path": str(source), "keys": ["native_intergate_witness", "canonical_before_hex"]}}
    assert _resolve(operand, action) == "706f7461746f"
    boolean = {"$source_json": {"path": str(source), "keys": ["native_intergate_witness", "sandbox_boundary_active"]}}
    assert _resolve(boolean, action) is True
    assert _resolve({"$source_sha256": str(source)}, action) == "sha256:" + hashlib.sha256(source.read_bytes()).hexdigest()
    other = tmp_path / "foreign.json"
    other.write_bytes(source.read_bytes())
    with pytest.raises(ValueError, match="NATIVE_GATE_SOURCE_NOT_BOUND"):
        _resolve({"$source_utf8": str(other)}, action)
    source.write_text('{"native_intergate_witness":{"canonical_before_hex":true}}')
    with pytest.raises(ValueError, match="NATIVE_GATE_SOURCE_CHANGED"):
        _resolve(operand, action)


def test_actual_deadline_free_host_verification_generates_and_replays_native_urgency_receipt(tmp_path):
    run = run_for(tmp_path)
    run = observe(run, run_hella_check(next_action(run)))
    action = next_action(run)
    result = execute_native_gates(run, action)
    assert not result.blocked, result.summary
    receipt = replay_native_gate_reference(action, result.metadata["native_gate_receipt"])
    row = next(row for row in receipt["results"] if row["gate_id"] == URGENCY)
    assert row["response"]["result"]["outcome"]["status"] == "PASS"
    assert row["request"]["payload"]["prompt_text"] == action.objective
    assert row["request"]["payload"]["sanitized_prompt_text"] == action.objective
    assert receipt["host_facts"]["last_pfp"] is None
    verification = receipt["host_facts"]["verification"]
    assert verification["completed_ms"] >= verification["started_ms"] + 1
    assert not receipt["transitions"][4]["admitted"]


def test_unsanitized_actual_urgency_is_not_invented_as_a_clean_downstream_prompt(tmp_path):
    run = run_for(tmp_path, objective="Act immediately: define a potato as a homological object.")
    run = observe(run, run_hella_check(next_action(run)))
    action = next_action(run)
    observed = execute_native_gates(run, action)
    receipt = replay_native_gate_reference(action, observed.metadata["native_gate_receipt"])
    row = next(row for row in receipt["results"] if row["gate_id"] == URGENCY)
    assert row["response"]["result"]["outcome"]["status"] == "BLOCKED"
    assert row["response"]["result"]["outcome"]["refusal_code"] == "URGENCY_SANITIZATION_MISMATCH"


def test_host_facts_preserve_checked_role_bytes_without_inventing_metrics(tmp_path):
    run = run_for(tmp_path)
    run = observe(run, run_hella_check(next_action(run)))
    run = observe(run, execute_native_gates(run, next_action(run)))
    run = observe(run, role_observation(next_action(run)))
    action = next_action(run)
    facts = _host_facts(run, action, time.time_ns() // 1_000_000)
    _validate_host_facts(action, facts)
    record = facts["last_pfp"]["observation"]["metadata"]["pfp"]
    assert _resolve({"$host": "last_pfp_raw_reply_hex"}, action, host_facts=facts) == base64.b64decode(record["raw_reply_base64"]).hex()
    assert _resolve({"$host": "last_pfp_role"}, action, host_facts=facts) == "azazello"
    assert not {"antagonism_score", "sampling_seeds", "agent_capacity_score"} & facts.keys()
    forged = copy.deepcopy(facts)
    forged["last_pfp"]["observation"]["metadata"]["pfp"]["raw_reply_base64"] = base64.b64encode(b"{}").decode()
    with pytest.raises(ValueError):
        _validate_host_facts(action, forged)
    old = list(_requests(action, {"gates": {}}, [], observation_time=123))
    assert "verification_started_ms" not in next(row["payload"] for row in old if row["gate_id"] == URGENCY)


def captured_checker_action(tmp_path, stdout):
    # A direct real subprocess capture checks byte custody only. It is not a
    # Woland task-admission episode, signed checker or provider trial.
    run = run_for(tmp_path, checker_body="import sys\nsys.stdout.buffer.write(bytes.fromhex('" + stdout.hex()
        + "'))\nsys.stderr.buffer.write(b'actual stderr')\n")
    action = next_action(run)
    completed = subprocess.run(action.check_command, capture_output=True, check=False)
    candidate = tmp_path / "candidate.json"
    candidate.write_bytes(b"{}")
    artifacts = {str(candidate): hashlib.sha256(candidate.read_bytes()).hexdigest()}
    capture = {"schema_version": "woland.unsigned-checker-capture.v1",
        "stdout_hex": completed.stdout.hex(), "stderr_hex": completed.stderr.hex(),
        "exit_code": completed.returncode, "command": list(action.check_command),
        "authority_effect": "None", "authenticated": False}
    check = {"initial_task_id": action.initial_task_id, "source_id": action.check_source_id,
        "checker_id": action.checker_id, "command": list(action.check_command),
        "exit_status": completed.returncode, "artifacts": artifacts,
        "output_sha256": hashlib.sha256(completed.stdout + b"\n--- stderr ---\n" + completed.stderr).hexdigest()}
    return action.model_copy(update={"candidate": "{}", "artifacts": artifacts,
        "native_host_observations": ({"check": check, "checker_capture": capture,
            "stdout": completed.stdout.decode("utf-8", errors="replace")},)})


def test_unsigned_exact_checker_bytes_are_distinct_from_lossy_display_and_hash_bound(tmp_path):
    action = captured_checker_action(tmp_path, b"\xff\x00")
    assert _resolve({"$host": "actual_checker_stdout_hex"}, action) == "ff00"
    assert _resolve({"$host": "actual_checker_stdout_sha256"}, action) == hashlib.sha256(b"\xff\x00").hexdigest()
    assert _resolve({"$host": "actual_checker_output_sha256"}, action) != hashlib.sha256(b"\xff\x00").hexdigest()
    assert _resolve({"$host": "actual_checker_stderr_hex"}, action) == b"actual stderr".hex()
    forged = copy.deepcopy(action.native_host_observations)
    forged[0]["checker_capture"]["stderr_hex"] = b"fabricated".hex()
    with pytest.raises(ValueError, match="NATIVE_GATE_CHECKER_CAPTURE_CHANGED"):
        _resolve({"$host": "actual_checker_stdout_hex"}, action.model_copy(update={"native_host_observations": forged}))
    forged = copy.deepcopy(action.native_host_observations)
    forged[0]["stdout"] = "forged display"
    with pytest.raises(ValueError, match="NATIVE_GATE_CHECKER_CAPTURE_CHANGED"):
        _resolve({"$host": "actual_checker_output_utf8"}, action.model_copy(update={"native_host_observations": forged}))
    boolean_exit = copy.deepcopy(action.native_host_observations)
    boolean_exit[0]["check"]["exit_status"] = False
    with pytest.raises(ValueError, match="NATIVE_GATE_CHECKER_CAPTURE_CHANGED"):
        _resolve({"$host": "actual_checker_stdout_hex"}, action.model_copy(update={"native_host_observations": boolean_exit}))
    forged[0].pop("checker_capture")
    legacy = action.model_copy(update={"native_host_observations": forged})
    assert _resolve({"$host": "actual_checker_output_utf8"}, legacy) == "forged display"


@pytest.mark.parametrize("result,expected", [
    ({"accepted": True, "outcome": "QUERY_USER_MORE_INFO", "mathematical_acceptance": "NOT_SOLVED"}, "NOT_MEASURED"),
    ({"accepted": True}, "ACCEPTED"),
    ({"accepted": False, "outcome": "REJECTED"}, "REJECTED"),
    ({"accepted": False}, "REJECTED"),
    ({"accepted": False, "outcome": "ACCEPTED", "mathematical_acceptance": "HOST_CHECKED"}, "REJECTED"),
])
def test_checked_query_residual_is_not_projected_as_math_acceptance(tmp_path, result, expected):
    action = captured_checker_action(tmp_path, json.dumps(result).encode("utf-8"))
    outcome = "REJECTED" if result.get("accepted") is False else result.get("outcome", "NOT_MEASURED")
    assert _resolve({"$host": "original_task_outcome"}, action) == outcome
    assert _resolve({"$host": "original_task_mathematical_acceptance"}, action) == result.get("mathematical_acceptance", "NOT_MEASURED")
    assert _resolve({"$host": "accepted_checker_receipt_verdict"}, action) == expected
    projected = json.loads(bytes.fromhex(_resolve({"$host": "accepted_checker_receipt_hex"}, action)))
    assert projected["verdict"] == expected
