"""Public replay controls with real coordinator history and synthetic host I/O."""

import hashlib
import json
import sys

import pytest

from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure import pilot035_play as play
from omega_engine_woland.infrastructure import teamwork_intelligence_host as host
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import (
    fixture_acceptance, fixture_host_observation, role_observation,
)
from omega_engine_woland.use_cases.teamwork import (
    drive_teamwork, next_action, observe, resume_teamwork,
)


ACTUAL = {"accepted": True, "finite_result": "synthetic-control"}


def _dispatch(action):
    if action.communication != "host":
        return role_observation(action, artifacts={"fixture-candidate": "f" * 64}
            if action.kind in ("build", "repair") else None)
    result = fixture_host_observation(action)
    if action.kind == "recheck":
        raw = json.dumps(ACTUAL).encode("utf-8")
        capture = {"stdout_hex": raw.hex(), "stderr_hex": "", "exit_code": 0,
            "command": list(action.check_command), "authority_effect": "None", "authenticated": False}
        result = result.model_copy(update={
            "metadata": {**result.metadata, "checker_capture": capture},
            "check": result.check.model_copy(update={"output_sha256": hashlib.sha256(
                raw + b"\n--- stderr ---\n").hexdigest()}),
        })
    return result


@pytest.fixture(scope="module")
def histories():
    run = create_teamwork_run("Replay exact recorded work", historical_v3=True,
        acceptance_check=fixture_acceptance(), max_actions=80)
    while next_action(run).kind != "learn":
        run = observe(run, _dispatch(next_action(run)))
    ordinary = drive_teamwork(run, _dispatch)
    stopped = drive_teamwork(observe(run, role_observation(next_action(run), blocked=True)), _dispatch)
    continued = resume_teamwork(stopped, parent_state_path="retained-fixture.json",
        parent_state_sha256="a" * 64, reason="Replay a supported learner continuation")
    return {False: ordinary, True: drive_teamwork(continued, _dispatch)}


def _seams(monkeypatch, final):
    monkeypatch.setattr(play, "_run", lambda path: (final, {}, None, None))
    monkeypatch.setattr(play, "_evaluate", lambda *args: dict(ACTUAL))
    monkeypatch.setattr(host, "_current_artifacts", lambda artifacts: None)
    monkeypatch.setattr(host, "_current_checker", lambda action: None)
    monkeypatch.setattr(host, "validate_ddc_context", lambda action: None)


@pytest.mark.parametrize("continued", [False, True])
def test_public_replay_keeps_continuation_markers_inside_each_prefix(histories, monkeypatch, tmp_path, capsys, continued):
    final = histories[continued]
    state = tmp_path / "state.json"
    retained = final.model_dump_json().encode("utf-8")
    state.write_bytes(retained)
    _seams(monkeypatch, final)
    assert main(["pilot035", "replay", "--state", str(state)]) == 0
    result = json.loads(capsys.readouterr().out)
    assert result == {"status": "REPLAYED", "original_checks": 2,
        "external_provider_dispatches": 0, "retinue_coverage": final.retinue_coverage,
        "work_status": "completed", "authority_effect": "None"}
    if not continued:
        assert result == play.replay(state)
    assert state.read_bytes() == retained and final.model_dump_json().encode("utf-8") == retained


def test_public_replay_still_refuses_changed_checker_capture(histories, monkeypatch, tmp_path, capsys):
    final = histories[True]
    index = next(i for i, item in enumerate(final.observations) if "checker_capture" in item.metadata)
    observation = final.observations[index]
    captured = {**observation.metadata["checker_capture"], "exit_code": 1}
    changed = observation.model_copy(update={"metadata": {**observation.metadata, "checker_capture": captured}})
    final = final.model_copy(update={"observations": (*final.observations[:index], changed,
        *final.observations[index + 1:])})
    _seams(monkeypatch, final)
    assert main(["pilot035", "replay", "--state", str(tmp_path / "not-read.json")]) == 2
    assert json.loads(capsys.readouterr().out)["reason"] == "PILOT035_REPLAY_CAPTURE_MISMATCH"


def test_other_pilot_commands_keep_the_pinned_adapter(monkeypatch):
    seen = []
    monkeypatch.setattr(play, "main", lambda args: seen.append(args) or 17)
    assert main(["pilot035", "next", "--state", "retained.json"]) == 17
    assert seen == [["next", "--state", "retained.json"]]


@pytest.fixture(scope="module")
def refused_history(tmp_path_factory):
    root = tmp_path_factory.mktemp("refused-history")
    parent_path = root / "retained-parent.json"
    binding = fixture_acceptance().model_copy(update={"operation": (
        sys.executable, "-B", "-m", play.__name__, "host-check", "--state", str(parent_path))})
    run = create_teamwork_run("Retain an unavailable historical check", historical_v3=True,
        acceptance_check=binding, max_actions=80, max_repairs=0)
    while next_action(run).kind != "learn":
        run = observe(run, _dispatch(next_action(run)))
    parent = drive_teamwork(observe(run, role_observation(next_action(run), blocked=True)), _dispatch)
    retained = parent.model_dump_json().encode()
    parent_path.write_bytes(retained)
    run = resume_teamwork(parent, parent_state_path=str(parent_path),
        parent_state_sha256=hashlib.sha256(retained).hexdigest(), reason="Continue the original learner")
    while next_action(run).kind != "recheck":
        run = observe(run, _dispatch(next_action(run)))
    result = _dispatch(next_action(run))
    refusal = {"status": "REFUSED", "reason": "PILOT035_CHECK_NOT_PENDING", "authority_effect": "None"}
    raw = json.dumps(refusal).encode()
    capture = {**result.metadata["checker_capture"], "stdout_hex": raw.hex(), "exit_code": 2}
    failed = result.model_copy(update={"metadata": {**result.metadata, "checker_capture": capture},
        "check": result.check.model_copy(update={"exit_status": 2, "output_sha256": hashlib.sha256(
            raw + b"\n--- stderr ---\n").hexdigest()}), "findings": ("Original task check failed: exit 2",)})
    final = drive_teamwork(observe(run, failed), _dispatch)
    return run, parent, parent_path, capture, refusal, final


def test_replay_preserves_reproduced_state_bound_refusal(refused_history, monkeypatch, tmp_path):
    from omega_engine_woland.infrastructure import pilot035_replay as replay

    _run, parent, parent_path, _capture, _refusal, final = refused_history
    _seams(monkeypatch, final)
    monkeypatch.setattr(play, "_run", lambda path: (
        parent if path.resolve() == parent_path.resolve() else final, {}, None, None))
    record = replay.replay(tmp_path / "unused.json")
    assert record["work_status"] == "partial"
    assert record["original_checks"] == 2
    assert record["reproduced_unavailable_checks"] == 1
    assert record["accepted_checks"] == 1


@pytest.mark.parametrize("change", ["reason", "exit", "stderr", "command", "unbound_parent", "foreign_parent", "parent_hash", "pending"])
def test_known_refusal_requires_exact_capture_and_retained_parent(refused_history, monkeypatch, change):
    from omega_engine_woland.infrastructure import pilot035_replay as replay

    run, parent, _path, capture, refusal, _final = refused_history
    action, stderr = next_action(run), b""
    capture, refusal = dict(capture), dict(refusal)
    monkeypatch.setattr(play, "_run", lambda path: (parent, {}, None, None))
    expected = "PILOT035_REPLAY_CAPTURE_MISMATCH"
    if change == "reason":
        refusal["reason"] = "SOME_OTHER_FAILURE"
    elif change == "exit":
        capture["exit_code"] = 1
    elif change == "stderr":
        stderr = b"additional failure"
    elif change == "command":
        action = action.model_copy(update={"check_command": (*action.check_command[:-1], "foreign-parent.json")})
    elif change == "unbound_parent":
        run = run.model_copy(update={"continuations": ()})
        expected = "PILOT035_REPLAY_REFUSAL_PARENT_REQUIRED"
    elif change == "foreign_parent":
        parent = parent.model_copy(update={"run_id": "foreign-task"})
        expected = "PILOT035_REPLAY_REFUSAL_PARENT_MISMATCH"
    elif change == "parent_hash":
        run = run.model_copy(update={"continuations": (run.continuations[0].model_copy(
            update={"parent_state_sha256": "0" * 64}),)})
        expected = "CONTINUATION_PARENT_CHANGED"
    else:
        monkeypatch.setattr(replay, "next_action", lambda value: action)
        expected = "PILOT035_REPLAY_REFUSAL_NOT_REPRODUCED"
    with pytest.raises(ValueError, match=expected):
        replay._reproduce_not_pending(run, action, capture, refusal, stderr)


def test_historical_artifact_lookup_is_path_and_digest_bound(tmp_path):
    from omega_engine_woland.infrastructure import pilot035_replay as replay

    path = tmp_path / "changed.txt"
    path.write_bytes(b"new version")
    old = hashlib.sha256(b"retained old version").hexdigest()
    expected = {str(path): old}
    snapshots = {(str(path), old)}
    assert replay._historical_artifacts(expected, snapshots) == (str(path),)
    with pytest.raises(ValueError, match="ARTIFACT_CHANGED"):
        replay._historical_artifacts(expected, {(str(path) + "-other", old)})
    with pytest.raises(ValueError, match="ARTIFACT_CHANGED"):
        replay._historical_artifacts(expected, {(str(path), "0" * 64)})
