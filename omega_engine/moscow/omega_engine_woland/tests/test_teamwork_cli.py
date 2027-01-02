"""CLI is a thin host exchange, with no second workflow decision tree."""

import hashlib
import json
import sys
import tempfile
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.entrypoints.cli import main as cli_main
from omega_engine_woland.infrastructure.teamwork_file_host import file_text_executor
from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    bind_acceptance,
    bind_episode_admission,
)
from omega_engine_woland.infrastructure.teamwork_retinue import (
    create_teamwork_run,
)
from omega_engine_woland.use_cases.teamwork import (
    TeamworkAction,
    TeamworkObservation,
    TeamworkRun,
    drive_teamwork,
)


def main(args):
    """Explicit host fixture acceptance for tests of the exchange/transport."""
    if args[1] in ("start", "run"):
        args = [*args[:2], "--historical-v3", *args[2:]]
    if args[1] in ("start", "run") and "--checker-id" not in args:
        args = [*args, "--checker-id", "exchange.fixture.v1", "--check-command",
                sys.executable, "-c", "raise SystemExit(0)"]
    return cli_main(args)


def start_teamwork(*args, **kwargs):
    kwargs.setdefault("acceptance_check", bind_acceptance("exchange.fixture.v1",
                       (sys.executable, "-c", "raise SystemExit(0)")))
    kwargs.setdefault("historical_v3", True)
    return create_teamwork_run(*args, **kwargs)


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def test_cli_host_exchange_matches_python_callback(tmp_path, capsys):
    state, result_file = tmp_path / "task.json", tmp_path / "result.json"
    artifact, host_file = tmp_path / "hello.txt", tmp_path / "host.json"
    assert main(["teamwork", "start", "--objective", "Write hello", "--state", str(state),
                 "--run-id", "shared"]) == 0
    initial = json.loads(capsys.readouterr().out)
    assert initial["work_status"] == "pending_host"
    assert initial["next_action"]["role_id"] == "hella"
    original = TeamworkRun.model_validate_json(state.read_bytes())
    reported = []
    while initial["next_action"]:
        action = initial["next_action"]
        if action["communication"] == "deterministic":
            assert initial["pfp_turn"] is None
            assert main(["teamwork", "check", "--state", str(state)]) == 0
            reported.append(TeamworkObservation.model_validate(json.loads(state.read_text())["observations"][-1]))
            initial = json.loads(capsys.readouterr().out)
            continue
        if action["communication"] == "host":
            operation = action["kind"].replace("_", "-")
            options = ["--output-dir", str(tmp_path / "native")] if operation.startswith("ddc-") else []
            assert main(["teamwork", operation, "--state", str(state), *options]) == 0
            reported.append(TeamworkRun.model_validate_json(state.read_bytes()).observations[-1])
            initial = json.loads(capsys.readouterr().out)
            continue
        properties = initial["pfp_turn"]["response_schema"]["properties"]
        answer = "hello"
        if action["kind"] in ("review", "learn"):
            answer = {"summary": "Reviewed the greeting", "findings": []}
        if action["kind"] == "learn":
            answer.update(lessons=[], no_change_reason="Existing guidance covers this small greeting task.")
            program = action["ddc_program"]
            answer.update(consumed_ddc_root=program["binding"]["semantic_ddc_root"],
                consumed_procedure_sha256=hashlib.sha256(json.dumps(program["binding"],
                    sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest())
        result_file.write_text(json.dumps({
            **{key: properties[key]["const"] for key in ("task_id", "attempt_id", "input_sha256")},
            "answer": answer,
        }))
        options = []
        if action["kind"] == "build":
            artifact.write_text("hello")
            host_file.write_text(TeamworkObservation(action_id=action["action_id"], worker="actual test host",
                summary="Read fixture greeting", artifacts={str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}).model_dump_json())
            options = ["--host-result", str(host_file)]
        assert main(["teamwork", "submit", "--state", str(state),
                     "--raw-reply", str(result_file), *options]) == 0
        reported.append(TeamworkObservation.model_validate(json.loads(state.read_text())["observations"][-1]))
        initial = json.loads(capsys.readouterr().out)

    recorded = iter(reported)
    python_run = drive_teamwork(
        original, lambda action: next(recorded)
    )
    assert json.loads(state.read_text()) == python_run.model_dump(mode="json")
    assert initial["work_status"] == "completed"
    assert initial["evidence_verdict"] == "CHECK_PASSED"  # the passing host check decides (Q2 = A)
    assert len(reported) == 28 and python_run.retinue_coverage["complete"]
    assert initial["post_run_learning"]["status"] == "HOST_REPORTED_COMPLETE"


def test_unchecked_observation_leaves_state_bytes_unchanged(tmp_path, capsys):
    state, result = tmp_path / "task.json", tmp_path / "result.json"
    main(["teamwork", "start", "--objective", "Task", "--state", str(state)])
    assert main(["teamwork", "check", "--state", str(state)]) == 0
    before = state.read_bytes()
    result.write_text(json.dumps({"action_id": "stale", "worker": "host", "summary": "Wrong"}))
    assert main(["teamwork", "submit", "--state", str(state), "--result", str(result)]) == 2
    assert state.read_bytes() == before
    assert "PFP_RAW_REPLY_REQUIRED" in capsys.readouterr().out


@pytest.mark.parametrize("selected_timeout", [None, 120])
def test_cli_recheck_uses_operator_timeout_and_existing_episode_ledger(
    tmp_path, capsys, monkeypatch, selected_timeout,
):
    from omega_engine_woland.infrastructure import teamwork_intelligence_host as host
    from omega_engine_woland.tests.teamwork_support import advance_until

    # Synthetic role history selects the real child/ledger boundary under test.
    artifact = tmp_path / "artifact.txt"
    artifact.write_text("current checked bytes", encoding="utf-8")
    run = advance_until(start_teamwork("Check the current artifact"), kind="recheck",
        artifacts={str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()})
    run = run.model_copy(update={"episode_binding": bind_episode_admission(
        run, tmp_path / "episodes.sqlite3")})
    state = tmp_path / "run.json"
    state.write_text(run.model_dump_json(), encoding="utf-8")
    observed_timeouts = []
    execute = host._execute_recheck

    def observed(action, *, timeout):
        observed_timeouts.append(timeout)
        return execute(action, timeout=timeout)

    monkeypatch.setattr(host, "_execute_recheck", observed)
    options = [] if selected_timeout is None else ["--timeout-seconds", str(selected_timeout)]
    assert cli_main(["teamwork", "recheck", "--state", str(state), *options]) == 0
    capsys.readouterr()
    finished = TeamworkRun.model_validate_json(state.read_bytes())
    check = finished.observations[-1]
    assert check.check.exit_status == 0
    assert observed_timeouts == [60 if selected_timeout is None else selected_timeout]
    if selected_timeout is not None:
        assert check.metadata["host_check_timeout_seconds"] == selected_timeout
    else:
        assert "host_check_timeout_seconds" not in check.metadata
    import sqlite3
    with sqlite3.connect(run.episode_binding["path"]) as ledger:
        assert ledger.execute("SELECT COUNT(*) FROM episodes").fetchone() == (1,)


def test_bare_ide_run_reports_pending_and_does_not_create_output(tmp_path, capsys):
    output = tmp_path / "not-created.md"
    assert main(["teamwork", "run", "--objective", "Draft", "--output", str(output)]) == 0
    response = json.loads(capsys.readouterr().out)
    assert response["work_status"] == "pending_host"
    assert response["executor_binding"] == "IDE_SESSION_REQUIRED"
    assert not output.exists()


def test_remote_review_cannot_accept_file_changed_during_call(tmp_path):
    from omega_engine_woland.tests.teamwork_support import advance_until, role_observation
    from omega_engine_woland.use_cases.teamwork import next_action, observe

    output = tmp_path / "draft.txt"
    def remote(action):
        if action.kind == "review":
            output.write_text("intervening change")
        return role_observation(action, content="draft")
    executor = file_text_executor(remote, output)
    run = advance_until(start_teamwork("Draft"), kind="build")
    built = executor(next_action(run))
    assert not built.blocked and output.read_text() == "draft"
    run = observe(run, built)
    result = executor(next_action(run))
    assert result.blocked
    assert result.metadata["failure_code"] == "ARTIFACT_CHANGED"
    assert result.metadata["pfp"]["raw_reply_base64"]
    assert output.read_text() == "intervening change"


def test_wrong_provider_result_does_not_write_file(tmp_path):
    output = tmp_path / "draft.txt"
    executor = file_text_executor(lambda action: TeamworkObservation(
        action_id="wrong", worker="provider", summary="Wrong", content="draft"
    ), output)
    result = executor(TeamworkAction(action_id="one", kind="build", objective="Draft", instructions="Build"))
    assert result.blocked
    assert not output.exists()


def test_persist_reuses_existing_ic_resolver_and_writer(tmp_path, monkeypatch, capsys):
    from omega_engine_operating_system.adapters.intelligence_custody import intelligence_root
    from omega_engine_woland.entrypoints.teamwork_cli import _persist
    from omega_engine_woland.use_cases import skill_run_persistence
    monkeypatch.setattr(intelligence_root, "resolve_intelligence_repo_root", lambda: tmp_path)
    calls = []
    def writer(destination, **request):
        calls.append((destination, request))
        return Ok(destination / "runs" / request["task_key"])
    monkeypatch.setattr(skill_run_persistence, "persist_skill_run", writer)
    assert _persist(start_teamwork("Pending host", run_id="sample")) == 0
    assert calls[0][0] == tmp_path / "_ic" / "woland"
    assert calls[0][1]["work_status"] == "partial"
    assert calls[0][1]["verdict"] == "OPEN_RESIDUAL"


def test_openrouter_cli_binds_budget_to_saved_run_and_objective(tmp_path, monkeypatch, capsys):
    from omega_engine_woland.infrastructure import teamwork_openrouter

    state, output = tmp_path / "remote.json", tmp_path / "proposal.txt"
    calls = []

    class Unavailable:
        # The run binds the executor's model (teamwork_cli._run_provider_binding),
        # so the fixture carries one; a bare lambda no longer stands in for it.
        def __init__(self, model):
            self.model = model

        def __call__(self, action):
            return TeamworkObservation(action_id=action.action_id,
                worker="fixture unavailable transport", summary="No model was sent", blocked=True,
                metadata={"role_id": action.role_id, "failure_code": "FIXTURE_TRANSPORT_UNAVAILABLE"})

    def factory(model, max_output_tokens, **options):
        calls.append(options)
        return Unavailable(model)

    monkeypatch.setattr(teamwork_openrouter, "create_openrouter_executor", factory)
    assert main(["teamwork", "run", "--executor", "openrouter", "--objective", "Bound this task",
        "--state", str(state), "--output", str(output), "--model", "fixture/model",
        "--max-cost-microusd", "50000"]) == 2
    saved = json.loads(state.read_text())
    assert calls[0]["run_id"] == saved["run_id"]
    assert calls[0]["objective_sha256"] == hashlib.sha256(saved["objective"].encode("utf-8")).hexdigest()
    assert calls[0]["accounting_path"] == state.with_suffix(".budget.sqlite3")
    assert calls[0]["max_cost_microusd"] == 50000
    assert calls[0]["allow_unbounded_cost"] is False
    assert calls[0]["max_estimated_cost_microusd"] is None
    assert not output.exists()


@pytest.mark.parametrize("crash_point", ["after-wire", "after-artifact", "after-observation"])
def test_paid_cli_resume_keeps_original_allowance_and_never_resends_build(tmp_path, monkeypatch, capsys, crash_point):
    from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway
    from omega_engine_woland.domain.providers.types import Provider
    from omega_engine_woland.entrypoints import teamwork_cli
    from omega_engine_woland.infrastructure import teamwork_openrouter
    from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway

    state, continued, output = tmp_path / "run.json", tmp_path / "continued.json", tmp_path / "artifact.txt"
    calls, configurations = [], []
    def wire(provider, model, request):
        public = json.loads(request.user)
        calls.append(public["attempt_id"])
        schema = public["answer_schema"]
        answer = "  retained paid artifact\n" if schema["type"] == "string" else dict(summary="Reviewed", findings=[])
        if "lessons" in schema.get("properties", {}):
            answer.update(lessons=[], no_change_reason="Existing owner guidance covers this fixture.")
            program = public["input"]["context"]["ddc_program"]
            answer.update(consumed_ddc_root=program["binding"]["semantic_ddc_root"],
                consumed_procedure_sha256=hashlib.sha256(json.dumps(program["binding"],
                    sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()).hexdigest())
        raw = json.dumps(dict(id="actual-" + public["attempt_id"], model=model,
            choices=[dict(message=dict(content=json.dumps({key: public[key] for key in
                ("task_id", "attempt_id", "input_sha256")} | {"answer": answer})))],
            usage=dict(prompt_tokens=20, completion_tokens=10, cost="0.000001"))).encode()
        return raw
    def factory(model, max_output_tokens, **options):
        configurations.append(options)
        provider = unbudgeted_gateway(provider=Provider.OPENROUTER, model=model, transport=wire,
            max_output_tokens=max_output_tokens)
        gateway = EstimatedBudgetGateway(provider, model=model, price=dict(catalog_sha256="test-price",
            row=dict(id=model, pricing=dict(prompt="0.0000001", completion="0.0000002"))),
            limit_microusd=options["max_estimated_cost_microusd"], max_calls=options["max_calls"],
            accounting_path=options["accounting_path"], run_id=options["run_id"],
            objective_sha256=options["objective_sha256"])
        return teamwork_openrouter.OpenRouterTeamworkExecutor(gateway, model, max_reply_repairs=0,
            recover_completed=options.get("recover_completed", False),
            recover_only_action_id=options.get("recover_only_action_id"))
    monkeypatch.setattr(teamwork_openrouter, "create_openrouter_executor", factory)
    real_save = teamwork_cli._save
    saves = []
    def crash_save(path, task, **kwargs):
        if kwargs.get("new"):
            return real_save(path, task, **kwargs)
        if task.observations[-1].metadata.get("role_id") != "jeremy":
            return real_save(path, task, **kwargs)
        saves.append(task)
        if crash_point == "after-observation":
            real_save(path, task, **kwargs)
        raise KeyboardInterrupt("simulated host interruption")
    monkeypatch.setattr(teamwork_cli, "_save", crash_save)
    if crash_point == "after-wire":
        real_host = teamwork_cli.drive_teamwork
        def wire_then_crash(task, host, **options):
            # Exercise the actual gateway and retain its reply before host application.
            config = task.provider_binding
            executor = factory(config["model"], config["max_output_tokens"], **{
                **config["financial_policy"], **{key: config["run_budget"][key] for key in
                ("run_id", "objective_sha256", "max_calls", "accounting_path")}})
            def intercept(action):
                if action.kind == "build":
                    executor(action)
                    raise KeyboardInterrupt("simulated after durable wire")
                return host(action)
            intercept.execution_mode = "openrouter"
            return real_host(task, intercept, **options)
        monkeypatch.setattr(teamwork_cli, "drive_teamwork", wire_then_crash)
    with pytest.raises(KeyboardInterrupt):
        main(["teamwork", "run", "--executor", "openrouter", "--objective", "Write a greeting",
            "--state", str(state), "--output", str(output), "--model", "vendor/text",
            "--max-estimated-cost-microusd", "50000", "--max-provider-calls", "22",
            "--max-output-tokens", "128", "--max-repairs", "0"])
    parent = state.read_bytes()
    assert len(calls) == 5
    monkeypatch.setattr(teamwork_cli, "_save", real_save)
    if crash_point == "after-wire":
        monkeypatch.setattr(teamwork_cli, "drive_teamwork", real_host)
    assert main(["teamwork", "resume", "--state", str(state), "--output", str(continued),
        "--reason", "Recover interrupted paid work"]) == 0
    restored = json.loads(continued.read_bytes())
    assert restored["provider_binding"]["run_budget"]["limit_microusd"] == 50000
    assert restored["provider_binding"]["run_budget"]["max_calls"] == 22
    assert Path(restored["provider_binding"]["run_budget"]["accounting_path"]) == state.with_suffix(".budget.sqlite3")
    # Twenty-one model roles plus the current post-learning Koroviev review.
    assert len(calls) == 22 and len(set(calls)) == 22
    assert output.read_bytes() == b"  retained paid artifact\n" and state.read_bytes() == parent
    assert not continued.with_suffix(".budget.sqlite3").exists()
    if crash_point != "after-observation":
        assert restored["observations"][5]["metadata"]["replayed_raw_reply"] is True


def test_paid_resume_without_original_ledger_refuses_before_credentials(tmp_path, monkeypatch, capsys):
    from omega_engine_woland.entrypoints import teamwork_cli
    from omega_engine_woland.infrastructure import teamwork_openrouter
    task = start_teamwork("Task", executor="openrouter")
    state, output = tmp_path / "legacy.json", tmp_path / "new.json"
    task = task.model_copy(update={"episode_binding": bind_episode_admission(task, tmp_path / "episodes.sqlite3")})
    teamwork_cli._save(state, task, new=True)
    monkeypatch.setattr(teamwork_openrouter, "create_openrouter_executor",
        lambda *args, **kwargs: pytest.fail("Missing financial binding acquired a gateway"))
    assert main(["teamwork", "resume", "--state", str(state), "--output", str(output),
        "--reason", "Recover"]) == 2
    assert "OPENROUTER_RESUME_UNBOUND" in capsys.readouterr().out and not output.exists()



def test_paid_resume_tampered_unbounded_policy_refuses_before_gateway_or_credentials(tmp_path, monkeypatch, capsys):
    from omega_engine_pfp.tests.test_estimated_gateway import actual_gateway
    from omega_engine_woland.entrypoints import teamwork_cli
    from omega_engine_woland.infrastructure import teamwork_openrouter
    gateway, calls = actual_gateway(tmp_path)
    task = start_teamwork("one original objective", executor="openrouter", run_id="objective-a")
    task = task.model_copy(update={"episode_binding": bind_episode_admission(task, tmp_path / "episodes.sqlite3")})
    task = task.model_copy(update={"provider_binding": dict(run_budget=gateway.binding,
        model="vendor/model", max_output_tokens=64, max_reply_repairs=0,
        output_path=str(tmp_path / "artifact.txt"), financial_policy=dict(
            max_cost_microusd=None, max_estimated_cost_microusd=None, allow_unbounded_cost=True))})
    parent, continued = tmp_path / "tampered.json", tmp_path / "continued.json"
    teamwork_cli._save(parent, task, new=True)
    original = parent.read_bytes()
    monkeypatch.setattr(teamwork_openrouter, "create_openrouter_executor",
        lambda *args, **kwargs: pytest.fail("Tampered allowance acquired credentials or transport"))
    assert main(["teamwork", "resume", "--state", str(parent), "--output", str(continued),
        "--reason", "Resume original allowance"]) == 2
    assert "DURABLE_RUN_FINANCIAL_POLICY_MISMATCH" in capsys.readouterr().out
    assert parent.read_bytes() == original and not continued.exists() and calls == []
