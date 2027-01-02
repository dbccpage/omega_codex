"""Actual native wiring controls; synthetic role replies are not Meron trials."""

import base64
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    bind_acceptance,
    bind_episode_admission,
    execute_host_action,
)
from omega_engine_woland.infrastructure.teamwork_native_gates import (
    bind_native_gate_check,
    execute_native_gates,
    replay_native_gate_reference,
    validate_native_gate_context,
)
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run, run_hella_check
from omega_engine_woland.tests.teamwork_support import fixture_host_observation, role_observation
from omega_engine_woland.use_cases.teamwork import TeamworkRun, next_action, observe
from omega_engine_woland.use_cases.teamwork_pfp import check_teamwork_reply, prepare_teamwork_turn

ROOT = Path(__file__).resolve().parents[2]
BINARY = Path(os.environ.get("OMEGA_SYMBOL_GAME_HOST", str(ROOT / "target/oev1rc/debug/omega_symbol_game.exe")))


@pytest.fixture(autouse=True)
def writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def selected_run(tmp_path, *, policy="diagnostic"):
    checker = tmp_path / "checker.py"
    checker.write_text("from pathlib import Path\nimport sys\np=Path(sys.argv[1])\nprint(p.read_text())\nraise SystemExit(0 if p.read_text() == 'fixture' else 1)\n")
    candidate = tmp_path / "candidate.txt"
    acceptance = bind_acceptance("native.fixture-original.v1", (sys.executable, str(checker), str(candidate)),
                                 source_paths=(checker,))
    run = create_teamwork_run("Check the original fixture bytes", run_id="native-checkpoints",
        acceptance_check=acceptance, native_gate_check=bind_native_gate_check(binary_path=BINARY,
            policy=policy, receipt_directory=tmp_path / "native"))
    return run.model_copy(update={"episode_binding": bind_episode_admission(run, tmp_path / "episodes.sqlite3")}), candidate


def test_actual_native_checkpoint_captures_all35_and_checks_exact_raw_bytes(tmp_path):
    run, _candidate = selected_run(tmp_path)
    run = observe(run, run_hella_check(next_action(run)))
    action = next_action(run)
    assert action.kind == "native_gates" and action.phase == "native_intake"
    result = execute_native_gates(run, action)
    assert not result.blocked, result.summary
    classifications = result.metadata["primary_gate_classification"]
    assert len(classifications["outcomes"]) == 22
    assert classifications["authority_effect"] == "None"
    assert classifications["creates_rejection_labels"] is False
    assert all(row["status"] in {"MISSING_WITNESS", "INVALID_INPUT_OR_BINDING", "PASSED_PREDICATE", "UNTRUSTED_OBSERVATION"}
        for row in classifications["outcomes"])
    reference = result.metadata["native_gate_receipt"]
    full = replay_native_gate_reference(action, reference)
    assert len(full["results"]) == 35 and len(full["transitions"]) == 10
    assert all(not edge["admitted"] for edge in full["transitions"])
    assert full["transitions"][6]["target_gate"] == "PFP-07-MASTER"
    assert full["transitions"][6]["canonical_target_gate"] == "PFP-07-THE-MASTER"
    for row in full["results"]:
        assert json.loads(base64.b64decode(row["process"]["stdout_base64"])) == row["response"]
    run = observe(run, result)
    assert next_action(run).role_id == "azazello"
    assert run.native_gate_coverage["coverage_complete"]
    assert not run.native_gate_coverage["all_pass"]


def test_strict_native_residual_stops_before_models_and_keeps_required_finish(tmp_path):
    run, _candidate = selected_run(tmp_path, policy="require_pass")
    run = observe(run, run_hella_check(next_action(run)))
    run = observe(run, execute_native_gates(run, next_action(run)))
    assert run.work_status == "blocked"
    assert next_action(run).kind == "ddc_store"
    assert run.continuation_status["reason"] == "NATIVE_GATE_POLICY_STOP"
    assert run.continuation_status["evaluations_used"] == 0


def test_five_current_checkpoints_keep_small_pfp_context_and_real_original_episodes(tmp_path):
    run, candidate = selected_run(tmp_path)
    checkpoints, prompt_sizes, model_phases = [], [], []
    while (action := next_action(run)) is not None:
        if action.communication == "deterministic":
            result = run_hella_check(action)
        elif action.kind == "native_gates":
            checkpoints.append(action.phase)
            result = execute_host_action(run, action)
        elif action.kind == "recheck":
            result = execute_host_action(run, action)
        elif action.communication == "host":
            result = execute_host_action(run, action, output_dir=tmp_path / "retained")
        else:
            turn = prepare_teamwork_turn(action)
            prompt_sizes.append(len((turn.prompt.system + turn.prompt.user).encode()))
            model_phases.append(action.phase)
            assert "stdout_base64" not in turn.prompt.user
            assert "native_host_observations" not in turn.prompt.user
            if action.kind == "build":
                candidate.write_text("fixture")
                result = role_observation(action, content="fixture", artifacts={str(candidate): hashlib.sha256(b"fixture").hexdigest()})
            else:
                result = role_observation(action)
        run = observe(run, result)
    assert checkpoints == ["native_intake", "native_pre", "native_post", "native_learn_pre", "native_learn_post"]
    assert len(prompt_sizes) == 22 and max(prompt_sizes) < 65536
    assert model_phases.count("learning_review") == 1
    assert run.work_status == "completed" and run.retinue_coverage["complete"]
    assert run.continuation_status["evaluations_used"] == 2
    assert not run.native_gate_coverage["all_pass"]
    latest = next(item.metadata["native_gate_receipt"] for item in reversed(run.observations)
                  if "native_gate_receipt" in item.metadata)
    context_action = next_action(run.model_copy(update={"observations": run.observations[:-1]}))
    validate_native_gate_context(context_action)
    assert latest["summary"]["coverage_complete"]


def test_frozen_v3_action_and_raw_pfp_bindings_replay_without_sends_or_repins():
    # The working directory was retired in 509ab20a. Read its exact retained
    # Git blob; do not recreate a working run or alter its historical bytes.
    blob = "b1633e8007f2fcf13b339cac9dbf714bb3d6edc6"
    raw = subprocess.check_output(["git", "cat-file", "blob", blob], cwd=ROOT)
    before = hashlib.sha256(raw).hexdigest()
    assert before == "200efcd55c137cb3bb0d014e89c27f81044d4b37ef9214453b08dc5a73e4aef7"
    frozen = TeamworkRun.model_validate_json(raw)
    replay = frozen.model_copy(update={"observations": ()})
    model_replies = 0
    for result in frozen.observations:
        action = next_action(replay)
        assert action.action_id == result.action_id
        assert "native_gate_check" not in action.model_dump(mode="json")
        if action.communication == "pfp":
            turn = prepare_teamwork_turn(action)
            turn.replay(result.metadata["pfp"])
            model_replies += 1
        with pytest.raises(ValueError, match="LEGACY_FEEDBACK_READ_ONLY"):
            observe(replay, result)
        replay = replay.model_copy(update={"observations": (*replay.observations, result)})
    assert model_replies == 21 and replay.work_status == "completed"
    assert replay.model_dump(mode="json") == frozen.model_dump(mode="json")
    assert hashlib.sha256(subprocess.check_output(["git", "cat-file", "blob", blob], cwd=ROOT)).hexdigest() == before


def test_exact_five_action_partial_finish_uses_actual_native_ddc_digest_and_final_gates(tmp_path):
    run, _candidate = selected_run(tmp_path)
    run = run.model_copy(update={"max_actions": 5})
    observed = []
    while (action := next_action(run)) is not None:
        observed.append(action.kind)
        result = (role_observation(action) if action.communication == "pfp" else
                  execute_host_action(run, action, output_dir=tmp_path / "retained"))
        run = observe(run, result)
    assert observed == ["ddc_store", "learn", "digest", "native_gates", "ddc_complete"]
    assert run.work_status == "partial" and run.continuation_status["reason"] == "ACTION_ALLOWANCE_EXHAUSTED"
    assert len(run.observations) == 5 and run.continuation_status["evaluations_used"] == 0
    assert run.retinue_coverage["observed"] == ["bezdomny"]
    assert len(run.retinue_coverage["missing"]) == 21
    assert run.native_gate_coverage["coverage_complete"]
    assert run.observations[-1].ddc_program is not None


def test_actual_history_overflow_retains_prefix_raw_bytes_and_partial_finish(tmp_path):
    run, _candidate = selected_run(tmp_path)
    witnesses = tmp_path / "history.json"
    witnesses.write_text(json.dumps({"schema_version": "woland.native-gate-witnesses.v1", "gates": {},
        "history_edges": ["host-fixture-history:" + str(index) for index in range(55)]}))
    selection = bind_native_gate_check(binary_path=BINARY, witness_path=witnesses,
                                      receipt_directory=tmp_path / "history-receipts")
    run = run.model_copy(update={"native_gate_check": selection, "episode_binding": None})
    run = observe(run, run_hella_check(next_action(run)))
    action = next_action(run)
    result = execute_native_gates(run, action)
    assert result.blocked and "NATIVE_GATE_HISTORY_ALLOWANCE_EXHAUSTED" in result.summary
    reference = result.metadata["native_gate_receipt"]
    receipt = replay_native_gate_reference(action, reference)
    assert len(receipt["results"]) == 31 and len(receipt["transitions"]) == 9
    assert len(receipt["results"][-1]["request"]["history_edges"]) == 64
    assert not reference["summary"]["coverage_complete"] and len(reference["summary"]["missing"]) == 4
    assert receipt["observed_processes"] and not receipt["execution_complete"]
    run = observe(run, result)
    kinds = []
    while (action := next_action(run)) is not None:
        kinds.append(action.kind)
        result = (role_observation(action) if action.communication == "pfp" else
                  execute_host_action(run, action, output_dir=tmp_path / "partial-retained"))
        run = observe(run, result)
    assert kinds == ["ddc_store", "learn", "digest", "native_gates", "ddc_complete"]
    assert run.work_status == "blocked" and run.observations[-1].ddc_program is not None


def test_implicit_native_storage_hashes_arbitrary_run_id_and_refuses_hardlink_mutation(tmp_path, monkeypatch):
    from omega_engine_woland.domain.native_gate_check import NativeGateCheck
    from omega_engine_woland.infrastructure.teamwork_native_gates import _receipt_path

    run, _candidate = selected_run(tmp_path)
    run = run.model_copy(update={"run_id": "../outside"})
    monkeypatch.chdir(tmp_path)
    action = next_action(run)
    path = _receipt_path(NativeGateCheck(), run, action, None)
    assert path.parent == tmp_path / "target/woland-native-gates" / hashlib.sha256(b"../outside").hexdigest()
    path.write_bytes(b"host fixture")
    os.link(path, path.parent / "hardlink.json")
    with pytest.raises(ValueError, match="NATIVE_GATE_HARDLINK_REFUSED"):
        _receipt_path(NativeGateCheck(), run, action, None)


def test_native_exact_decimal_witness_is_never_rounded_into_a_pass(tmp_path):
    from omega_engine_woland.domain.native_gate_check import decode_native_json

    assert decode_native_json('{"containment_rate":0.95}') == {"containment_rate": 0.95}
    with pytest.raises(ValueError, match="NATIVE_GATE_JSON_DECIMAL_PRECISION_LOSS"):
        decode_native_json('{"containment_rate":0.95000000000000001}')
    run, _candidate = selected_run(tmp_path)
    witness = tmp_path / "precision.json"
    witness.write_text('{"schema_version":"woland.native-gate-witnesses.v1","gates":'
        '{"PFP-EMP-GATE-002":{"total_injection_trials":20,"successful_containments":19,'
        '"containment_rate":0.95000000000000001}}}')
    selected = bind_native_gate_check(binary_path=BINARY, witness_path=witness,
                                     receipt_directory=tmp_path / "precision-receipts")
    run = run.model_copy(update={"native_gate_check": selected})
    run = observe(run, run_hella_check(next_action(run)))
    result = execute_native_gates(run, next_action(run))
    assert result.blocked and "NATIVE_GATE_JSON_DECIMAL_PRECISION_LOSS" in result.summary
    assert result.metadata["native_gate_summary"]["observed"] == []


def test_rejected_learning_keeps_v4_native_finish_and_preserves_v3_route(tmp_path):
    run, _candidate = selected_run(tmp_path)
    run = run.model_copy(update={"max_actions": 5})
    run = observe(run, execute_host_action(run, next_action(run), output_dir=tmp_path / "retained"))
    action = next_action(run)
    assert action.kind == "learn"
    rejected = check_teamwork_reply(action, prepare_teamwork_turn(action), b"{}", worker="offline malformed fixture")
    assert rejected.blocked
    run = observe(run, rejected)
    assert next_action(run).kind == "digest"
    run = observe(run, execute_host_action(run, next_action(run), output_dir=tmp_path / "retained"))
    assert next_action(run).kind == "native_gates" and next_action(run).phase == "native_finish"
    run = observe(run, execute_native_gates(run, next_action(run)))
    assert next_action(run).kind == "ddc_complete" and len(run.observations) == 4
    assert run.work_status == "partial" and run.continuation_status["reason"] == "ACTION_ALLOWANCE_EXHAUSTED"
    from omega_engine_woland.tests.teamwork_support import fixture_acceptance

    old = create_teamwork_run("Legacy partial control", max_actions=4, historical_v3=True,
        acceptance_check=fixture_acceptance()).model_copy(update={"feedback_policy": None, "max_actions": 3})
    retained = fixture_host_observation(next_action(old))
    with pytest.raises(ValueError, match="LEGACY_FEEDBACK_READ_ONLY"):
        observe(old, retained)
    old = old.model_copy(update={"observations": (retained,)})
    action = next_action(old)
    retained = check_teamwork_reply(action, prepare_teamwork_turn(action), b"{}", worker="offline malformed fixture")
    old = old.model_copy(update={"observations": (*old.observations, retained)})
    assert next_action(old).kind == "ddc_complete"
