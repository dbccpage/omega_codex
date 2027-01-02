"""Current IDE and provider turns share the executable PFP boundary."""

import base64
import hashlib
import json
import sys
import tempfile
from dataclasses import replace

import pytest

from omega_engine_woland.entrypoints.teamwork_cli import main
from omega_engine_woland.tests.test_teamwork_openrouter import (
    Gateway,
    OfflineFixtureOpenRouterTeamworkExecutor,
    action,
)


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


@pytest.mark.parametrize("kind,answer", [
    ("build", "   "),
    ("review", {"summary": "   ", "findings": []}),
    ("review", {"summary": "A concrete review", "findings": ["   "]}),
    ("learn", {"summary": "A concrete lesson", "findings": [], "lessons": ["   "]}),
])
def test_blank_role_text_is_not_admitted(kind, answer, tmp_path):
    from omega_engine_woland.use_cases.teamwork_pfp import (
        check_teamwork_reply,
        prepare_teamwork_turn,
    )

    if kind == "learn":
        from omega_engine_woland.tests.test_teamwork_ddc_host import stored
        from omega_engine_woland.use_cases.teamwork import next_action
        pending = next_action(stored(tmp_path)[0])
    else:
        pending = action(kind=kind)
    turn = prepare_teamwork_turn(pending)
    if kind == "learn":
        answer = {**answer, "consumed_ddc_root": pending.ddc_program.binding.semantic_ddc_root,
                  "consumed_procedure_sha256": pending.ddc_program.procedure_sha256}
    bad = envelope({"response_schema": turn.prompt.response_schema}, answer)
    assert check_teamwork_reply(pending, turn, bad, worker="current IDE session").blocked
    benign = "A concrete artifact" if kind == "build" else {"summary": "A concrete review", "findings": []}
    if kind == "learn":
        benign["lessons"] = ["Retain the source contract when repairing replies."]
        benign["no_change_reason"] = "The lesson changes no file."
        benign.update(consumed_ddc_root=pending.ddc_program.binding.semantic_ddc_root,
                      consumed_procedure_sha256=pending.ddc_program.procedure_sha256)
    good = envelope({"response_schema": turn.prompt.response_schema}, benign)
    assert not check_teamwork_reply(pending, turn, good, worker="current IDE session").blocked
    if kind == "learn":
        missing = dict(benign)
        missing.pop("no_change_reason")
        retained = check_teamwork_reply(
            pending, turn, envelope({"response_schema": turn.prompt.response_schema}, missing),
            worker="current IDE session")
        assert retained.blocked and retained.metadata["failure_code"] == "LEARNING_OUTCOME_REQUIRED"
        remote = check_teamwork_reply(
            pending, turn, envelope({"response_schema": turn.prompt.response_schema}, missing),
            worker="openrouter:vendor/model")
        assert not remote.blocked and remote.metadata["proposed_only"] is True


def envelope(prepared, answer):
    fields = prepared["response_schema"]["properties"]
    return json.dumps({key: fields[key]["const"] for key in (
        "task_id", "attempt_id", "input_sha256")} | {"answer": answer}).encode()


def start_checked(state, capsys, *, run_id):
    assert main(["start", "--objective", "Draft hello", "--state", str(state),
        "--run-id", run_id, "--checker-id", "pfp-fixture.v1", "--check-command",
        sys.executable, "-c", "raise SystemExit(0)"]) == 0
    assert json.loads(capsys.readouterr().out)["pfp_turn"] is None
    assert main(["check", "--state", str(state)]) == 0
    return advance_cli_host(state, json.loads(capsys.readouterr().out), capsys)


def advance_cli_host(state, report, capsys):
    """Execute returned host stages; an existing stop still retains its finish."""
    while report["next_action"] and report["next_action"]["communication"] in {"host", "deterministic"}:
        action = report["next_action"]
        operation = "check" if action["communication"] == "deterministic" else action["kind"].replace("_", "-")
        options = (["--output-dir", str(state.parent / "native")]
                   if operation in {"digest", "ddc-store", "ddc-complete"} else [])
        code = main([operation, "--state", str(state), *options])
        report = json.loads(capsys.readouterr().out)
        assert "next_action" in report, report
        assert code == (2 if report["work_status"] == "blocked" else 0)
    return report


def advance_cli_to(state, reply, report, kind, capsys):
    while report["next_action"] and report["next_action"]["kind"] != kind:
        action = report["next_action"]
        if action["communication"] in {"host", "deterministic"}:
            report = advance_cli_host(state, report, capsys)
            continue
        answer = "hello" if action["kind"] in ("build", "repair") else {
            "summary": "A concrete fixture contribution from " + action["role_id"], "findings": []}
        if action["kind"] == "learn":
            answer.update(lessons=[], no_change_reason="The existing owner covers this fixture.", **consumption(report))
        reply.write_bytes(envelope(report["pfp_turn"], answer))
        options = ["--host-result", str(host_artifact(state, action, answer))] if action["kind"] in ("build", "repair") else []
        code = main(["submit", "--state", str(state), "--raw-reply", str(reply), *options])
        report = json.loads(capsys.readouterr().out)
        assert code == (2 if report["work_status"] == "blocked" else 0)
    return report


def host_artifact(state, action, content):
    from omega_engine_woland.use_cases.teamwork import TeamworkObservation

    artifact, sidecar = state.parent / "candidate.txt", state.parent / "host.json"
    artifact.write_text(content)
    sidecar.write_text(TeamworkObservation(action_id=action["action_id"], worker="actual fixture host",
        summary="Read current fixture artifact", artifacts={str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}).model_dump_json())
    return sidecar


def consumption(report):
    program = report["next_action"]["ddc_program"]
    return {"consumed_ddc_root": program["binding"]["semantic_ddc_root"],
        "consumed_procedure_sha256": hashlib.sha256(json.dumps(program["binding"],
            sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest()}


def test_current_ide_prepared_brief_and_submitted_raw_reply(tmp_path, capsys):
    state, reply = tmp_path / "state.json", tmp_path / "raw.json"
    report = start_checked(state, capsys, run_id="ide-pfp")
    report = advance_cli_to(state, reply, report, "build", capsys)
    assert report["pfp_turn"]["cost_usd"] is None
    assert "untrusted proposal" in report["pfp_turn"]["system"]
    build_action_id = report["next_action"]["action_id"]
    raw = envelope(report["pfp_turn"], "hello")
    reply.write_bytes(raw)
    sidecar = host_artifact(state, report["next_action"], "hello")
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply), "--host-result", str(sidecar)]) == 0
    report = json.loads(capsys.readouterr().out)
    saved = json.loads(state.read_text())
    observed = next(item for item in saved["observations"] if item["action_id"] == build_action_id)
    assert observed["content"] == "hello" and observed["metadata"]["cost_usd"] is None
    assert base64.b64decode(observed["metadata"]["pfp"]["raw_reply_base64"]) == raw
    assert observed["metadata"]["pfp"]["evidence_grade"] == "UNVERIFIED"
    report = advance_cli_to(state, reply, report, "learn", capsys)
    reply.write_bytes(envelope(report["pfp_turn"], {"summary": "No focused defects", "findings": [],
        "lessons": ["Retain the binding."], "no_change_reason": "The existing owner covers this fixture.", **consumption(report)}))
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 0
    report = advance_cli_to(state, reply, json.loads(capsys.readouterr().out), "completed", capsys)
    assert report["next_action"] is None and report["work_status"] == "completed"


def test_ide_learn_without_outcome_keeps_the_raw_reply(tmp_path, capsys):
    state, reply = tmp_path / "state.json", tmp_path / "raw.json"
    report = start_checked(state, capsys, run_id="ide-learn")
    report = advance_cli_to(state, reply, report, "learn", capsys)
    prepared = report["pfp_turn"]
    answer = {"summary": "A concrete lesson", "findings": [], "lessons": ["Keep the raw reply."], **consumption(report)}
    raw = envelope(prepared, answer)
    reply.write_bytes(raw)
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 2
    saved = json.loads(state.read_text(encoding="utf-8"))
    observed = saved["observations"][-1]
    assert observed["blocked"] is True
    assert observed["metadata"]["failure_code"] == "LEARNING_OUTCOME_REQUIRED"
    assert base64.b64decode(observed["metadata"]["pfp"]["raw_reply_base64"]) == raw


def test_wrong_task_ide_reply_retained_and_resume_keeps_original_run(tmp_path, capsys):
    state, reply, continued = tmp_path / "state.json", tmp_path / "raw", tmp_path / "continued.json"
    report = start_checked(state, capsys, run_id="original")
    prepared, refused_action_id = report["pfp_turn"], report["next_action"]["action_id"]
    seat = report["next_action"]["role_id"]
    raw = envelope(prepared, {"summary": "Intake", "findings": []}).replace(b'"original"', b'"other"')
    reply.write_bytes(raw)
    # reply_retry_policy (W-01): the same seat is asked again, four attempts in all, then the run stops.
    for _attempt in range(3):
        assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 0
        report = json.loads(capsys.readouterr().out)
        assert report["work_status"] != "blocked" and report["next_action"]["role_id"] == seat
        assert report["next_action"]["action_id"] != refused_action_id
        reply.write_bytes(envelope(report["pfp_turn"], {"summary": "Intake", "findings": []}).replace(
            b'"original"', b'"other"'))
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 2
    report = json.loads(capsys.readouterr().out)
    report = advance_cli_to(state, reply, report, "learn", capsys)
    reply.write_bytes(envelope(report["pfp_turn"], {"summary": "Retained the typed refusal", "findings": [],
        "lessons": [], "no_change_reason": "The binding fixture needs no source change.", **consumption(report)}))
    assert main(["submit", "--state", str(state), "--raw-reply", str(reply)]) == 2
    report = advance_cli_to(state, reply, json.loads(capsys.readouterr().out), "completed", capsys)
    assert report["next_action"] is None and report["work_status"] == "blocked"
    stopped = state.read_bytes()
    assert main(["resume", "--state", str(state), "--output", str(continued),
        "--reason", "Repair the malformed current-IDE reply"]) == 0
    resumed = json.loads(continued.read_text())
    assert state.read_bytes() == stopped and resumed["run_id"] == "original"
    assert resumed["observations"] == json.loads(stopped)["observations"]
    retained = next(item for item in resumed["observations"] if item["action_id"] == refused_action_id)
    assert base64.b64decode(retained["metadata"]["pfp"]["raw_reply_base64"]) == raw


def test_bounded_reply_repair_reuses_gateway_and_keeps_both_raw_replies():
    class RecoveringGateway(Gateway):
        def complete_result(self, request, **options):
            result = super().complete_result(request, **options)
            if len(self.calls) == 1:
                return replace_result(result, "malformed first reply")
            return result
    def replace_result(result, content):
        from omega_engine_operations.domain.rop.result import Ok
        wire = json.loads(result.value.reply_bytes)
        wire["choices"][0]["message"]["content"] = content
        return Ok(replace(result.value, candidate=replace(result.value.candidate, content=content),
            reply_bytes=json.dumps(wire).encode()))
    gateway = RecoveringGateway("repaired proposal")
    observed = OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model", max_reply_repairs=1)(action())
    assert not observed.blocked and observed.content == "repaired proposal"
    assert len(gateway.calls) == 2 and observed.metadata["reply_repairs_used"] == 1
    attempts = observed.metadata["pfp_attempts"]
    assert len(attempts) == 2
    assert base64.b64decode(attempts[0]["pfp"]["raw_reply_base64"]) == b"malformed first reply"
    assert attempts[1]["pfp"]["schema_valid"]
    assert attempts[0]["pfp"]["binding"]["task_id"] == attempts[1]["pfp"]["binding"]["task_id"]


def test_failed_repair_preserves_prior_reply_and_bounded_http_error_bytes():
    from omega_engine_woland.domain.providers.attempt import (
        ProviderFailure,
        RetryClass,
        TransportFailure,
    )

    raw_error = b'{"error":{"message":"untrusted provider diagnostic"}}'
    failure = ProviderFailure("PROVIDER_HTTP_400", "provider.completion", RetryClass.TERMINAL,
        "failed-repair", TransportFailure("PROVIDER_HTTP_400", reply_bytes=raw_error, http_status=400))
    class FailRepairGateway(Gateway):
        def complete_result(self, request, **options):
            if self.calls:
                self.failure = failure
            return super().complete_result(request, **options)
    gateway = FailRepairGateway("first malformed reply", raw=True)
    observed = OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model", max_reply_repairs=1)(action())
    assert observed.blocked and len(gateway.calls) == 2
    assert base64.b64decode(observed.metadata["raw_reply_base64"]) == raw_error
    assert observed.metadata["http_status"] == 400
    assert "untrusted provider diagnostic" not in observed.summary
    prior = observed.metadata["pfp_attempts"][0]["pfp"]
    assert base64.b64decode(prior["raw_reply_base64"]) == b"first malformed reply"
