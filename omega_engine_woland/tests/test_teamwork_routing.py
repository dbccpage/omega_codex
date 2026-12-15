"""Task guidance and optional tools retain every governed v3 contribution."""

import hashlib
import json
import sys

import pytest

from omega_engine_woland.entrypoints.teamwork_cli import main
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import (
    fixture_acceptance,
    fixture_host_observation,
    role_observation,
)
from omega_engine_woland.use_cases.teamwork import (
    RETINUE_ROLE_ORDER,
    TeamworkBrief,
    TeamworkObservation,
    TeamworkRun,
    drive_teamwork,
    next_action,
    observe,
    tool_unavailable,
)
from omega_engine_woland.use_cases.teamwork_pfp import check_teamwork_reply, prepare_teamwork_turn


def new_run(**kwargs):
    return create_teamwork_run("Keep the actual task", acceptance_check=fixture_acceptance(),
        historical_v3=True, **kwargs)


def fixture_step(action):
    if action.communication == "host":
        return fixture_host_observation(action)
    return role_observation(action, artifacts={"fixture-candidate": "f" * 64}
        if action.kind in ("build", "repair") else None)


def until_role(run, role):
    while next_action(run).role_id != role:
        run = observe(run, fixture_step(next_action(run)))
    return run


@pytest.mark.parametrize("policy,expected_actions", [
    ("semantic_digestion_v1", 28), ("semantic_digestion_v2", 29),
])
def test_optional_tool_uses_actual_local_alternative_without_skipping_any_role(
        tmp_path, policy, expected_actions):
    manual, artifact = tmp_path / "manual.txt", tmp_path / "answer.txt"
    manual.write_text("Actual local guidance")
    brief = TeamworkBrief(builder="local file worker", skills=("woland",),
        deliverable=str(artifact), constraints=("Read the actual manual",), scene="workshop")
    # Exercise both retained v1 and current v2 coordinator contracts.
    run = until_role(new_run(brief=brief).model_copy(update={"feedback_policy": policy}), "jeremy")
    original = next_action(run)
    run = tool_unavailable(run, tool="browser", reason="Browser unavailable", optional=True,
        alternative="Read manual.txt", operator="local file worker", skills=("existing-reader",))
    action = next_action(run)
    assert action.kind == original.kind and action.role_id == original.role_id == "jeremy"
    assert action.plan_sha256 == original.plan_sha256 and action.brief == brief
    assert action.artifacts == original.artifacts and action.findings == original.findings
    assert "jeremy" not in run.retinue_coverage["observed"]
    assert action.operator == "local file worker" and action.route.tool == "browser"
    assert "Read manual.txt" in prepare_teamwork_turn(action).prompt.user
    assert "mandatory role" in action.instructions

    def host(pending):
        if pending.role_id == "jeremy":
            artifact.write_text(manual.read_text())
            return role_observation(pending, content=artifact.read_text(),
                artifacts={str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()})
        return fixture_step(pending)

    finished = drive_teamwork(run, host)
    assert artifact.read_bytes() == manual.read_bytes()
    assert finished.work_status == "completed" and finished.retinue_coverage["complete"]
    assert finished.retinue_coverage["observed"] == list(RETINUE_ROLE_ORDER)
    assert len(finished.observations) == expected_actions
    assert finished.continuation_status["evaluations_used"] == 2
    if policy == "semantic_digestion_v2":
        assert finished.observations[-2].metadata["learning_stage"] == "review"
        assert not finished.continuation_status["semantic_review_pending"]
    assert finished.observations[5].blocked and finished.executor == "ide"
    # The bound host check passed on the final bytes, so it decides (verdict.py).
    assert finished.run_id == original.run_id and finished.evidence_verdict == "CHECK_PASSED"


def test_repeated_alternative_keeps_candidate_and_finishes_with_no_progress():
    run = until_role(new_run(), "koroviev")
    original = next_action(run)
    options = dict(tool="browser", reason="Unavailable", optional=True, alternative="Read local docs")
    run = tool_unavailable(run, **options)
    assert next_action(run).role_id == "koroviev"
    run = tool_unavailable(run, **options)
    assert next_action(run).kind == "ddc_store" and run.work_status == "partial"
    finished = drive_teamwork(run, fixture_step)
    assert finished.continuation_status["reason"] == "NO_PROGRESS"
    assert finished.work_status == "partial" and next_action(finished) is None
    assert finished.observations[-4].ddc_program.premises["artifacts"] == original.artifacts
    assert finished.observations[-3].metadata["consumed_ddc_root"]
    assert "koroviev" in finished.retinue_coverage["missing"]


@pytest.mark.parametrize("code", ["PERMISSION_DENIED", "CHECKER_UNAVAILABLE", "CALL_ALLOWANCE_EXHAUSTED"])
def test_optional_metadata_does_not_bypass_required_failure(code):
    run = until_role(new_run(), "jeremy")
    action = next_action(run)
    run = observe(run, TeamworkObservation(action_id=action.action_id, worker="actual host",
        summary=code, blocked=True, metadata={"role_id": action.role_id, "failure_code": code,
            "optional_route": {"tool": "browser", "alternative": "Local docs"}}))
    assert run.work_status == "blocked" and next_action(run).kind == "ddc_store"
    assert run.continuation_status["reason"] == code


@pytest.mark.parametrize("role", ["hella", "host_acceptance"])
def test_required_host_operation_never_accepts_alternative(role):
    run = until_role(new_run(), role)
    with pytest.raises(ValueError, match="OPTIONAL_ROUTE_REQUIRED"):
        tool_unavailable(run, tool="required operation", reason="Unavailable", optional=True,
            alternative="Skip it")


def test_malformed_pfp_cannot_be_relabelled_as_optional_failure():
    run = until_role(new_run(), "jeremy")
    action = next_action(run)
    bad = check_teamwork_reply(action, prepare_teamwork_turn(action), b"{}", worker="actual host")
    bad = bad.model_copy(update={"metadata": {**bad.metadata, "failure_code": "OPTIONAL_TOOL_UNAVAILABLE",
        "optional_route": {"tool": "browser", "alternative": "Local docs"}}})
    run = observe(run, bad)
    assert run.work_status == "blocked" and next_action(run).kind == "ddc_store"


def test_optional_failure_cannot_rebind_the_retained_candidate():
    run = until_role(new_run(), "koroviev")
    action = next_action(run)
    attempted = TeamworkObservation(action_id=action.action_id, worker="actual host", summary="Optional tool missing",
        blocked=True, artifacts={"foreign-candidate": "a" * 64},
        metadata={"role_id": action.role_id, "failure_code": "OPTIONAL_TOOL_UNAVAILABLE",
            "optional_route": {"tool": "browser", "alternative": "Local docs"}})
    with pytest.raises(ValueError, match="OPTIONAL_ROUTE_CONTEXT_CHANGED"):
        observe(run, attempted)


def test_cli_brief_and_route_share_governed_python_state(tmp_path, capsys):
    from omega_engine_woland.infrastructure.teamwork_intelligence_host import bind_acceptance

    state = tmp_path / "task.json"
    command = (sys.executable, "-c", "pass")
    assert main(["start", "--objective", "Read docs", "--state", str(state), "--run-id", "parity",
        "--historical-v3",
        "--builder", "local worker", "--skill", "woland", "--deliverable", "answer",
        "--checker-id", "local.v1", "--check-command", *command]) == 0
    first = json.loads(capsys.readouterr().out)
    python_run = create_teamwork_run("Read docs", run_id="parity", checker_id="local.v1",
        historical_v3=True,
        check_command=command, acceptance_check=bind_acceptance("local.v1", command),
        brief=TeamworkBrief(builder="local worker", skills=("woland",), deliverable="answer"))
    assert first["next_action"]["action_id"] == next_action(python_run).action_id
    assert main(["check", "--state", str(state)]) == 0
    capsys.readouterr()
    current = TeamworkRun.model_validate_json(state.read_bytes())
    python_run = tool_unavailable(current, tool="browser", reason="Missing", optional=True,
        alternative="Read local docs", operator="local worker")
    assert main(["tool-unavailable", "--state", str(state), "--tool", "browser", "--reason", "Missing",
        "--optional", "--alternative", "Read local docs", "--operator", "local worker"]) == 0
    capsys.readouterr()
    assert TeamworkRun.model_validate_json(state.read_bytes()) == python_run
    assert next_action(python_run).role_id == "azazello"


def test_historical_absent_policy_preserves_main_v3_read_only_bindings():
    run = create_teamwork_run("Stable v3 bindings", run_id="binding-control",
        acceptance_check=fixture_acceptance(), historical_v3=True).model_copy(update={"feedback_policy": None})
    assert next_action(run).action_id == "896369c8762fcd876038ce0ced53acb14cfc534547e4a02194cdb6e9daaa4ea0"
    historical_observation = role_observation(next_action(run))
    with pytest.raises(ValueError, match="LEGACY_FEEDBACK_READ_ONLY"):
        observe(run, historical_observation)
    run = run.model_copy(update={"observations": (historical_observation,)})
    action = next_action(run)
    assert action.action_id == "9a4e79a396c5838c85ebda1381b25b0af11d8d275b6c62e0639e709f561ba9e0"
    assert prepare_teamwork_turn(action).binding["input_sha256"] == "cb26f18d92446ed328c3d17260abacfef7241db894ec39430e140c7204bcf44e"
    assert action.model_dump(exclude={"brief", "operator", "route"}) == action.model_dump()


def test_fresh_feedback_policy_cannot_be_removed_or_skip_native_intake():
    run = new_run()
    assert run.feedback_policy == "semantic_digestion_v2"
    run = observe(run, fixture_step(next_action(run)))
    with pytest.raises(ValueError, match="ACTION_MISMATCH"):
        next_action(run.model_copy(update={"feedback_policy": None}))
    run = until_role(run, "host_ddc_store")
    action = next_action(run)
    missing = fixture_host_observation(action).model_copy(update={"intelligence": None})
    with pytest.raises(ValueError, match="RUN_INTAKE_REQUIRED"):
        observe(run, missing)


def test_legacy_direct_remote_action_stops_before_accounting_or_dispatch():
    from omega_engine_woland.infrastructure.teamwork_openrouter import OpenRouterTeamworkExecutor

    class NoAccessGateway:
        def __getattribute__(self, name):
            pytest.fail("Historical action touched accounting/provider: " + name)

    action = next_action(until_role(new_run(), "jeremy"))
    with pytest.raises(ValueError, match="LEGACY_FEEDBACK_READ_ONLY"):
        OpenRouterTeamworkExecutor(NoAccessGateway(), "fixture/model")(
            action.model_copy(update={"feedback_policy": None}))
    # The current action reaches the existing real-accounting guard unchanged.
    with pytest.raises(ValueError, match="WOLAND_RUN_BUDGET_REQUIRED"):
        OpenRouterTeamworkExecutor(NoAccessGateway(), "fixture/model")(action)


def test_post_learning_digest_boundary_preserves_the_entire_stopped_tail():
    """Pure v3 compatibility shape; native v4 adds its separate final-gate slot."""
    attempted_clean_digest = []

    def host(action):
        if action.kind == "digest" and not action.stopped_status:
            attempted_clean_digest.append(action.action_id)
            return fixture_host_observation(action, blocked=True)
        return fixture_step(action)

    run = drive_teamwork(new_run(max_actions=27), host)
    assert not attempted_clean_digest
    assert len(run.observations) == run.max_actions == 27
    assert run.work_status == "partial"
    assert run.continuation_status["reason"] == "ACTION_ALLOWANCE_EXHAUSTED"
    assert [item.metadata["role_id"] for item in run.observations[-2:]] == [
        "host_digestion", "host_ddc_complete"]
