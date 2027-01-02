"""Pilot035 continuation keeps the immutable parent and checks the current child."""
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
import sys

import pytest

from omega_engine_woland.infrastructure import pilot035_continuation as continuation
from omega_engine_woland.infrastructure import pilot035_play as play
from omega_engine_woland.infrastructure import teamwork_intelligence_host as host
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import fixture_host_observation, role_observation
from omega_engine_woland.use_cases.teamwork import TeamworkRun, drive_teamwork, next_action, observe


@pytest.fixture
def stopped(tmp_path, monkeypatch):
    # Role/DDC observations here are synthetic controls. Keep real parent bytes,
    # checker source bindings, candidate readback, and episode ledger admission.
    monkeypatch.setattr(host, "_current_source", lambda action: None)
    monkeypatch.setattr(host, "validate_ddc_context", lambda *args, **kwargs: None)
    parent = tmp_path / "parent.json"
    acceptance = host.bind_acceptance("pilot035.finite-tao.v1", (
        sys.executable, "-B", "-m", play.__name__, "host-check", "--state", str(parent)),
        source_paths=(Path(play.__file__),))
    artifact = tmp_path / "candidate.json"
    artifact.write_text('{"finite":"candidate"}', encoding="utf-8")
    def dispatch(action):
        if action.communication == "host":
            result = fixture_host_observation(action)
            if action.kind == "recheck":
                return _captured(result, {"accepted": True, "candidate": action.candidate,
                    "external_provider_dispatches": 0})
            return result
        return role_observation(action, content=artifact.read_text(encoding="utf-8"),
            artifacts={str(artifact): sha256(artifact.read_bytes()).hexdigest()}
            if action.kind in ("build", "repair") else None)
    run = create_teamwork_run("Original finite task", historical_v3=True,
        acceptance_check=acceptance, max_actions=80)
    while next_action(run).kind != "learn":
        run = observe(run, dispatch(next_action(run)))
    run = drive_teamwork(observe(run, role_observation(next_action(run), blocked=True)), dispatch)
    binding = host.bind_episode_admission(run, tmp_path / "episodes.sqlite")
    run = run.model_copy(update={"episode_binding": binding})
    with sqlite3.connect(binding["path"]) as ledger:
        for ordinal, item in enumerate((row for row in run.observations
                if row.metadata.get("role_id") == "host_acceptance"), 1):
            ledger.execute("INSERT INTO episodes VALUES (?, ?, ?)",
                (item.action_id, ordinal, item.model_dump_json()))
    parent.write_text(run.model_dump_json(), encoding="utf-8")
    def load(path):
        current = TeamworkRun.model_validate_json(Path(path).read_bytes())
        return current, {"pilot_version": "pilot035.finite-tao.v1"}, None, None
    monkeypatch.setattr(play, "_run", load)
    monkeypatch.setattr(play, "_evaluate", lambda config, node, index, candidate:
        {"accepted": True, "candidate": candidate, "external_provider_dispatches": 0})
    return parent, run, dispatch


def _resumed(stopped, tmp_path):
    parent, original, dispatch = stopped
    child = tmp_path / "continued.json"
    continuation.resume(parent, child, reason="Retry the real current-state check")
    run = TeamworkRun.model_validate_json(child.read_bytes())
    assert next_action(run).kind == "ddc_store"
    run = observe(run, dispatch(next_action(run)))
    run = observe(run, dispatch(next_action(run)))
    assert next_action(run).kind == "recheck"
    child.write_text(run.model_dump_json(), encoding="utf-8")
    return child, run


def _captured(result, payload):
    raw = json.dumps(payload, ensure_ascii=False, sort_keys=True).encode()
    return result.model_copy(update={"check": result.check.model_copy(update={
        "output_sha256": sha256(raw + b"\n--- stderr ---\n").hexdigest()}),
        "metadata": {**result.metadata, "checker_capture": {
            "command": list(result.check.command), "stdout_hex": raw.hex(), "stderr_hex": "",
            "exit_code": 0, "authority_effect": "None", "authenticated": False}}})


def test_resumed_host_check_reads_child_and_preserves_original_scope(stopped, tmp_path):
    parent, original, _ = stopped
    retained = parent.read_bytes()
    child, current = _resumed(stopped, tmp_path)
    result = continuation.check(child)
    action = next_action(current)
    assert result["accepted"] and result["candidate"] == action.candidate
    assert result["continuation_binding"]["action_id"] == action.action_id
    assert result["continuation_binding"]["parent_state_sha256"] == sha256(retained).hexdigest()
    assert result["continuation_binding"]["predecessor_check_source_id"] == original.acceptance_check.source_id
    assert action.check_command[-1] == str(child)
    assert action.check_command != original.acceptance_check.operation
    assert current.acceptance_check == original.acceptance_check
    assert current.episode_binding == original.episode_binding
    assert [row.model_dump(mode="json") for row in current.observations[:len(original.observations)]] == [
        row.model_dump(mode="json") for row in original.observations]
    assert current.continuation_status["evaluations_used"] == original.continuation_status["evaluations_used"]
    assert parent.read_bytes() == retained
    assert play.main(["host-check", "--state", str(parent)]) == 2


def test_continuation_refuses_tampered_parent_before_checker(stopped, tmp_path, monkeypatch):
    parent, _, _ = stopped
    child, _ = _resumed(stopped, tmp_path)
    parent.write_bytes(parent.read_bytes() + b" ")
    monkeypatch.setattr(play, "_evaluate", lambda *args: pytest.fail("tampered parent reached checker"))
    with pytest.raises(ValueError, match="CONTINUATION_PARENT_CHANGED"):
        continuation.check(child)


def test_continuation_cannot_redirect_or_replace_the_checked_task(stopped, tmp_path):
    child, current = _resumed(stopped, tmp_path)
    redirected = tmp_path / "other.json"
    redirected.write_bytes(child.read_bytes())
    with pytest.raises(ValueError, match="PILOT035_CONTINUATION_BINDING_MISMATCH"):
        continuation.check(redirected)
    changed = current.model_copy(update={"objective": "Unrelated task"})
    child.write_text(changed.model_dump_json(), encoding="utf-8")
    with pytest.raises(ValueError, match="PILOT035_CONTINUATION_SCOPE_CHANGED|ACTION_MISMATCH"):
        continuation.check(child)


def test_existing_output_and_same_parent_path_are_preserved(stopped, tmp_path):
    parent, _, _ = stopped
    retained = parent.read_bytes()
    with pytest.raises(ValueError, match="CONTINUATION_PARENT_REQUIRED"):
        continuation.resume(parent, parent, reason="Must preserve parent")
    child = tmp_path / "exists.json"
    child.write_bytes(b"unrelated")
    with pytest.raises(ValueError, match="CONTINUATION_OUTPUT_EXISTS"):
        continuation.resume(parent, child, reason="Must preserve unrelated bytes")
    assert child.read_bytes() == b"unrelated" and parent.read_bytes() == retained


def test_lagging_parent_cannot_omit_an_already_spent_episode(stopped, tmp_path):
    parent, original, _ = stopped
    with sqlite3.connect(original.episode_binding["path"]) as ledger:
        count = ledger.execute("SELECT COUNT(*) FROM episodes").fetchone()[0]
        ledger.execute("INSERT INTO episodes VALUES (?, ?, NULL)", ("later-admitted-action", count + 1))
    child = tmp_path / "must-not-exist.json"
    with pytest.raises(ValueError, match="EPISODE_HISTORY_MISMATCH"):
        continuation.resume(parent, child, reason="Cannot erase the later evaluation")
    assert not child.exists()


def test_public_resume_refuses_corrupt_ledger_without_creating_a_child(stopped, tmp_path, capsys):
    from omega_engine_woland.entrypoints.cli import main

    parent, original, _ = stopped
    retained = parent.read_bytes()
    ledger = Path(original.episode_binding["path"])
    ledger.write_bytes(b"not a SQLite database")
    child = tmp_path / "must-not-exist.json"
    assert main(["pilot035", "resume", "--state", str(parent), "--output", str(child),
                 "--reason", "Continue without resetting spend"]) == 2
    refusal = json.loads(capsys.readouterr().out)
    assert refusal["status"] == "REFUSED"
    assert refusal["reason"].startswith("EPISODE_LEDGER_UNAVAILABLE:")
    assert refusal["authority_effect"] == "None"
    assert parent.read_bytes() == retained and not child.exists()
    assert ledger.read_bytes() == b"not a SQLite database"


def test_subprocess_main_keeps_the_registered_module_identity(stopped, tmp_path, monkeypatch):
    _parent, original, _ = stopped
    monkeypatch.setattr(continuation, "__name__", "__main__")
    assert continuation._command(original, tmp_path / "new.json")[3] == continuation.MODULE


def test_admitted_successor_check_spends_one_episode_and_replays_current_candidate(stopped, tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure.pilot035_replay import replay

    parent, original, dispatch = stopped
    retained = parent.read_bytes()
    child, run = _resumed(stopped, tmp_path)
    action = next_action(run)
    with sqlite3.connect(run.episode_binding["path"]) as ledger:
        before = ledger.execute("SELECT COUNT(*) FROM episodes").fetchone()[0]
    observed = host.admitted_recheck(run, action, evaluator=lambda current:
        _captured(fixture_host_observation(current), continuation.check(child)))
    run = drive_teamwork(observe(run, observed), dispatch)
    assert run.work_status == "completed"
    child.write_text(run.model_dump_json(), encoding="utf-8")
    with sqlite3.connect(run.episode_binding["path"]) as ledger:
        assert ledger.execute("SELECT COUNT(*) FROM episodes").fetchone()[0] == before + 1
    # DDC I/O is synthetic in this pure replay control; checker and candidate
    # source readbacks, real parent bytes, and the admitted ledger remain real.
    monkeypatch.setattr(host, "validate_ddc_context", lambda *args, **kwargs: None)
    assert replay(child)["status"] == "REPLAYED"
    assert parent.read_bytes() == retained
    assert run.episode_binding == original.episode_binding


def test_successor_capture_provenance_cannot_be_forged(stopped, tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure.pilot035_replay import replay

    _parent, _original, dispatch = stopped
    child, run = _resumed(stopped, tmp_path)
    payload = continuation.check(child)
    payload["continuation_binding"]["candidate_sha256"] = "0" * 64
    result = _captured(fixture_host_observation(next_action(run)), payload)
    run = drive_teamwork(observe(run, result), dispatch)
    child.write_text(run.model_dump_json(), encoding="utf-8")
    monkeypatch.setattr(host, "validate_ddc_context", lambda *args, **kwargs: None)
    with pytest.raises(ValueError, match="PILOT035_REPLAY_CHECK_MISMATCH"):
        replay(child)
