"""Host-neutral IDE ingress checks actual PFP bytes before host file readback."""

import base64
import hashlib
import json
import sys
import tempfile

import pytest

from omega_engine_woland.entrypoints.teamwork_cli import main
from omega_engine_woland.use_cases.teamwork import TeamworkObservation


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def start(tmp_path, capsys):
    state = tmp_path / "state.json"
    assert main(["start", "--objective", "Propose a concrete repair", "--state", str(state),
        "--run-id", "ide-gate", "--checker-id", "ide-fixture.v1", "--historical-v3", "--check-command",
        sys.executable, "-c", "raise SystemExit(0)"]) == 0
    return state, advance_to_build(state, json.loads(capsys.readouterr().out), tmp_path, capsys)


def advance_to_build(state, report, tmp_path, capsys):
    """Complete real Hella and typed intake fixtures before the producer turn."""
    reply = tmp_path / "intake-reply.json"
    while report["next_action"]["kind"] != "build":
        if report["next_action"]["communication"] == "deterministic":
            assert report["pfp_turn"] is None
            assert main(["check", "--state", str(state)]) == 0
        else:
            reply.write_bytes(raw_reply(report, {"summary": "Inspected task prerequisites", "findings": []}))
            assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 0
        report = json.loads(capsys.readouterr().out)
    assert report["next_action"]["role_id"] == "jeremy"
    return report


def raw_reply(report, answer):
    fields = report["pfp_turn"]["response_schema"]["properties"]
    return json.dumps({
        **{key: fields[key]["const"] for key in ("task_id", "attempt_id", "input_sha256")},
        "answer": answer,
    }).encode()


def host_artifact(tmp_path, report, content):
    artifact, sidecar = tmp_path / "actual.txt", tmp_path / "host.json"
    artifact.write_text(content)
    sidecar.write_text(TeamworkObservation(action_id=report["next_action"]["action_id"],
        worker="actual fixture host", summary="Read current artifact",
        artifacts={str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}).model_dump_json())
    return sidecar


@pytest.mark.parametrize("forged_metadata", [{}, {"pfp": {
    "schema_valid": True, "status": "HOST_ACCEPTED", "evidence_grade": "TASK_CHECKED",
    "raw_reply_base64": "ZmFrZQ==", "raw_reply_sha256": "0" * 64,
}}])
def test_unchecked_observation_cannot_bypass_pfp_with_forged_pass(tmp_path, capsys, forged_metadata):
    state, report = start(tmp_path, capsys)
    before = state.read_bytes()
    result = tmp_path / "forged-result.json"
    result.write_text(TeamworkObservation(
        action_id=report["next_action"]["action_id"], worker="claimed trusted host",
        summary="Claimed approval", content="unchecked model reply", metadata=forged_metadata,
    ).model_dump_json())
    assert main(["submit", "--state", str(state), "--result", str(result)]) == 2
    assert state.read_bytes() == before
    assert "PFP_RAW_REPLY_REQUIRED" in capsys.readouterr().out


@pytest.mark.parametrize("worker", ["Codex", "Claude Code", "Grok", "Antigravity"])
def test_supported_ide_labels_use_the_same_raw_reply_gate(tmp_path, capsys, worker):
    state, report = start(tmp_path, capsys)
    reply = tmp_path / "reply.json"
    raw = raw_reply(report, "Concrete proposal")
    reply.write_bytes(raw)
    sidecar = host_artifact(tmp_path, report, "Concrete proposal")
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply), "--worker", worker,
                 "--host-result", str(sidecar)]) == 0
    observed = json.loads(state.read_text())["observations"][-1]
    assert observed["worker"] == worker and observed["content"] == "Concrete proposal"
    assert base64.b64decode(observed["metadata"]["pfp"]["raw_reply_base64"]) == raw
    assert observed["metadata"]["pfp"]["evidence_grade"] == "UNVERIFIED"
    assert observed["metadata"]["cost_usd"] is None


def test_host_sidecar_only_attaches_actual_files_and_cannot_replace_checked_reply(tmp_path, capsys):
    state, report = start(tmp_path, capsys)
    reply, sidecar, artifact = tmp_path / "reply.json", tmp_path / "host.json", tmp_path / "actual.txt"
    artifact.write_text("Actual host-applied bytes")
    artifacts = {str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}
    raw = raw_reply(report, "Checked model proposal")
    reply.write_bytes(raw)
    sidecar.write_text(TeamworkObservation(
        action_id=report["next_action"]["action_id"], worker="host file tool",
        summary="Host readback", content="untrusted replacement", findings=("fake finding",),
        artifacts=artifacts, metadata={"pfp": {"status": "HOST_ACCEPTED"}, "can_authorize": True},
    ).model_dump_json())
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply),
        "--host-result", str(sidecar)]) == 0
    observed = json.loads(state.read_text())["observations"][-1]
    assert observed["content"] == "Checked model proposal" and observed["findings"] == []
    assert observed["artifacts"] == artifacts
    assert observed["metadata"]["host_artifacts_checked"] is True
    assert observed["metadata"]["pfp"]["status"] == "PROVIDER_COMPLETED"
    assert "can_authorize" not in observed["metadata"]


@pytest.mark.parametrize("mutation,reason", [("action", "ACTION_MISMATCH"), ("bytes", "ARTIFACT_CHANGED")])
def test_changed_or_foreign_host_artifacts_cannot_advance_state(tmp_path, capsys, mutation, reason):
    state, report = start(tmp_path, capsys)
    reply, sidecar, artifact = tmp_path / "reply.json", tmp_path / "host.json", tmp_path / "actual.txt"
    artifact.write_text("original")
    reply.write_bytes(raw_reply(report, "Checked proposal"))
    sidecar.write_text(TeamworkObservation(
        action_id="foreign" if mutation == "action" else report["next_action"]["action_id"],
        worker="host", summary="Host file observation",
        artifacts={str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()},
    ).model_dump_json())
    if mutation == "bytes":
        artifact.write_text("changed after observation")
    before = state.read_bytes()
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply),
        "--host-result", str(sidecar)]) == 2
    assert state.read_bytes() == before
    assert reason in capsys.readouterr().out


def test_invalid_raw_reply_cannot_be_overridden_by_host_sidecar(tmp_path, capsys):
    state, report = start(tmp_path, capsys)
    reply, sidecar = tmp_path / "reply.json", tmp_path / "host.json"
    reply.write_bytes(b"not the required JSON instance")
    sidecar.write_text(TeamworkObservation(
        action_id=report["next_action"]["action_id"], worker="host", summary="Claimed PASS",
        content="replacement", metadata={"pfp": {"schema_valid": True}},
    ).model_dump_json())
    # W-01: an invalid reply is retained and the same seat is asked again (exit 0, not blocked).
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply),
        "--host-result", str(sidecar)]) == 0
    again = json.loads(capsys.readouterr().out)["next_action"]
    assert again["role_id"] == report["next_action"]["role_id"]
    assert again["action_id"] != report["next_action"]["action_id"]
    observed = json.loads(state.read_text())["observations"][-1]
    assert observed["blocked"] and not observed["metadata"]["pfp"]["schema_valid"]
    assert observed["content"] == "" and observed["artifacts"] == {}


def test_source_bound_proposal_without_host_manifest_is_refused_then_resubmitted(tmp_path, capsys):
    source, state, reply = tmp_path / "source.json", tmp_path / "state.json", tmp_path / "reply.json"
    source.write_text(json.dumps({
        "receipt_id": "host-digestion", "timestamp_utc": "2026-10-12T18:00:00Z",
        "authority_effect": "None", "total_runs_examined": 1, "total_runs_archived": 0,
        "records": [], "blocked": [], "errors": ["repair this obstruction"], "warnings": [],
    }))
    assert main(["start", "--objective", "Repair the original task", "--state", str(state),
        "--source", str(source), "--initial-task-id", "original", "--checker-id", "check-v1",
        "--historical-v3", "--check-command", "not-executed-here"]) == 0
    report = json.loads(capsys.readouterr().out)
    report = advance_to_build(state, report, tmp_path, capsys)
    raw = raw_reply(report, "A proposal is not a host file change")
    reply.write_bytes(raw)
    before = state.read_bytes()
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 2
    refusal = capsys.readouterr().out
    assert "HOST_RESULT_FLAG_REQUIRED" in refusal and "--host-result" in refusal
    assert report["next_action"]["action_id"] in refusal
    # Refused before any state write: the build stays pending, so the cycle is not lost.
    assert state.read_bytes() == before
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply),
        "--host-result", str(host_artifact(tmp_path, report, "actual host bytes"))]) == 0
    capsys.readouterr()
    observed = json.loads(state.read_text())["observations"][-1]
    assert not observed["blocked"] and observed["metadata"]["host_artifacts_checked"] is True
    assert observed["metadata"]["pfp"]["schema_valid"] is True
    assert base64.b64decode(observed["metadata"]["pfp"]["raw_reply_base64"]) == raw
    assert observed["action_id"] == report["next_action"]["action_id"]


@pytest.mark.parametrize("stage", ["review", "learn"])
@pytest.mark.parametrize("mutated", [False, True])
def test_ordinary_ide_review_and_no_change_learning_recheck_host_artifacts(tmp_path, capsys, stage, mutated):
    state, reply, sidecar, artifact = (tmp_path / name for name in (
        "state.json", "reply.json", "host.json", "actual.txt"))
    assert main(["start", "--objective", "Repair a concrete file", "--state", str(state),
        "--run-id", "ordinary-file", "--checker-id", "ide-fixture.v1", "--historical-v3", "--check-command",
        sys.executable, "-c", "raise SystemExit(0)"]) == 0
    report = json.loads(capsys.readouterr().out)
    report = advance_to_build(state, report, tmp_path, capsys)
    artifact.write_text("actual checked bytes")
    sidecar.write_text(TeamworkObservation(
        action_id=report["next_action"]["action_id"], worker="host", summary="File readback",
        artifacts={str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()},
    ).model_dump_json())
    reply.write_bytes(raw_reply(report, "Concrete file proposal"))
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply),
        "--host-result", str(sidecar)]) == 0
    report = json.loads(capsys.readouterr().out)
    if stage == "learn":
        while report["next_action"]["kind"] == "review":
            reply.write_bytes(raw_reply(report, {"summary": "Reviewed unchanged bytes", "findings": []}))
            assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 0
            report = json.loads(capsys.readouterr().out)
        for operation in ("recheck", "ddc-store"):
            options = ["--output-dir", str(tmp_path / "native")] if operation == "ddc-store" else []
            assert main([operation, "--state", str(state), *options]) == 0
            report = json.loads(capsys.readouterr().out)
    assert report["next_action"]["kind"] == stage
    answer = {"summary": "No focused defects", "findings": []}
    if stage == "learn":
        answer.update(lessons=[], no_change_reason="Existing guidance is sufficient.")
        program = report["next_action"]["ddc_program"]
        answer.update(consumed_ddc_root=program["binding"]["semantic_ddc_root"],
            consumed_procedure_sha256=hashlib.sha256(json.dumps(program["binding"],
                sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest())
    reply.write_bytes(raw_reply(report, answer))
    if mutated:
        artifact.write_text("changed after the bound host observation")
    before = state.read_bytes()
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == (2 if mutated else 0)
    if mutated:
        assert state.read_bytes() == before
        assert "ARTIFACT_CHANGED" in capsys.readouterr().out
    else:
        report = json.loads(capsys.readouterr().out)
        observed = json.loads(state.read_text())["observations"][-1]
        assert not observed["blocked"] and observed["metadata"]["pfp"]["schema_valid"]
        if stage == "learn":
            assert main(["recheck", "--state", str(state)]) == 0
            capsys.readouterr()
            assert main(["digest", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 0
            report = json.loads(capsys.readouterr().out)
            reply.write_bytes(raw_reply(report, {"summary": "Reviewed digest", "findings": []}))
            assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 0
            capsys.readouterr()
            assert main(["ddc-complete", "--state", str(state), "--output-dir", str(tmp_path / "native")]) == 0



@pytest.mark.parametrize("kind", ["build", "repair"])
def test_v4_missing_host_result_uses_shared_refusal_without_recording(
        tmp_path, capsys, monkeypatch, kind):
    # A real v4 start needs the native binary, so a v3 run stands in and only the
    # pending action's workflow version is changed. The guard reads nothing else.
    from omega_engine_woland.entrypoints import teamwork_cli
    from omega_engine_woland.use_cases import teamwork_pfp

    state, report = start(tmp_path, capsys)
    reply = tmp_path / "reply.json"
    reply.write_bytes(raw_reply(report, "A proposal with no host readback"))
    real_next = teamwork_cli.next_action
    monkeypatch.setattr(teamwork_cli, "next_action", lambda task: real_next(task).model_copy(
        update={"workflow_version": "omega.woland.teamwork.v4", "kind": kind}))
    monkeypatch.setattr(teamwork_cli, "prepared_saved_turn", lambda *_a: None)
    monkeypatch.setattr(teamwork_pfp, "check_teamwork_reply", lambda action, *_a, **_k:
        TeamworkObservation(action_id=action.action_id, worker="ide", summary="checked"))
    before = state.read_bytes()
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 2
    assert state.read_bytes() == before
    refusal = capsys.readouterr().out
    assert "HOST_RESULT_FLAG_REQUIRED" in refusal and "--host-result" in refusal
