"""Governed workflow fixtures use real typed bytes; they are not model trials."""

import hashlib
import json

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import load_retinue_plan, run_hella_check
from omega_engine_woland.tests.teamwork_support import fixture_acceptance, fixture_host_observation
from omega_engine_woland.use_cases.teamwork import (
    RETINUE_ROLE_ORDER,
    TeamworkRun,
    drive_teamwork,
    next_action,
    observe,
    resume_teamwork,
)
from omega_engine_woland.use_cases.teamwork import (
    start_teamwork as _start_teamwork,
)


def start_teamwork(*args, **kwargs):
    kwargs.setdefault("acceptance_check", fixture_acceptance())
    return _start_teamwork(*args, **kwargs)


@pytest.fixture
def plan():
    return load_retinue_plan()


def reply(action, *, content="The candidate", findings=(), worker="fixture IDE host",
          no_change_reason="Existing owner guidance covers the observed case."):
    """Exercise canonical shape checking on independently supplied fixture bytes."""
    from omega_engine_woland.use_cases.teamwork_pfp import (
        check_teamwork_reply,
        prepare_teamwork_turn,
    )

    if action.communication == "deterministic":
        return run_hella_check(action)
    if action.communication == "host":
        return fixture_host_observation(action, findings=findings)
    answer = content if action.kind in ("build", "repair") else {
        "summary": f"Concrete fixture contribution for {action.role_id}", "findings": list(findings)}
    if action.kind == "learn":
        answer.update(lessons=["Keep observations bound to the original task."],
                      no_change_reason=no_change_reason,
                      consumed_ddc_root=action.ddc_program.binding.semantic_ddc_root,
                      consumed_procedure_sha256=action.ddc_program.procedure_sha256)
    turn = prepare_teamwork_turn(action)
    raw = json.dumps({**{key: turn.binding[key] for key in (
        "task_id", "attempt_id", "input_sha256")}, "answer": answer}).encode("utf-8")
    result = check_teamwork_reply(action, turn, raw, worker=worker)
    if action.kind in ("build", "repair") and not result.blocked:
        result = result.model_copy(update={"artifacts": {"fixture-candidate": hashlib.sha256(content.encode()).hexdigest()}})
    return result


def test_python_and_host_steps_repair_the_same_real_artifact(tmp_path, plan):
    artifact, actions = tmp_path / "greeting.txt", []

    def host(action):
        actions.append((action.role_id, action.kind))
        if action.kind == "repair":
            assert action.candidate == "helo\n"
            assert action.findings == ("Greeting is misspelled",)
        if action.kind in ("build", "repair"):
            artifact.write_text("hello\n" if action.kind == "repair" else "helo\n", newline="\n")
            return reply(action, content=artifact.read_text()).model_copy(update={
                "artifacts": {str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}})
        findings = ("Greeting is misspelled",) if (
            action.role_id == "koroviev" and artifact.read_text() == "helo\n") else ()
        return reply(action, findings=findings)

    initial = start_teamwork("Write hello", run_id="parity", max_actions=64, retinue_plan=plan)
    driven = drive_teamwork(initial, host)
    assert driven.work_status == "completed"
    # The bound host check passed on the final bytes, so it decides (verdict.py).
    assert driven.evidence_verdict == "CHECK_PASSED"
    assert artifact.read_bytes() == b"hello\n"
    assert [role for role, _kind in actions[:21]] == list(RETINUE_ROLE_ORDER[:21])
    assert actions[21] == ("margarita", "repair")
    assert [role for role, _kind in actions[22:37]] == list(RETINUE_ROLE_ORDER[6:21])
    assert actions[-5:] == [("bezdomny", "learn"), ("host_acceptance", "recheck"),
        ("host_digestion", "digest"), ("koroviev", "review"),
        ("host_ddc_complete", "ddc_complete")]
    assert actions[-1] == ("host_ddc_complete", "ddc_complete")
    assert driven.retinue_coverage["complete"]
    stepped = initial
    for observation in driven.observations:
        assert next_action(stepped).action_id == observation.action_id
        stepped = observe(stepped, observation)
    assert stepped == driven


def test_unbound_ide_is_pending_with_every_role_missing(plan):
    run = start_teamwork("Create a file", retinue_plan=plan)
    assert drive_teamwork(run) == run
    assert run.work_status == "pending_host"
    assert next_action(run).role_id == "hella"
    assert run.retinue_coverage["missing"] == list(RETINUE_ROLE_ORDER)


def test_stale_result_cannot_advance_another_task(plan):
    run = start_teamwork("First", run_id="one", retinue_plan=plan)
    foreign = next_action(start_teamwork("Second", run_id="two", retinue_plan=plan))
    with pytest.raises(ValueError, match="ACTION_MISMATCH"):
        observe(run, reply(foreign))


def test_repeated_findings_exhaust_one_repair_without_loop_or_success(plan):
    def host(action):
        return reply(action, findings=("Still broken",) if action.role_id == "koroviev" else ())

    run = drive_teamwork(start_teamwork("Repair", max_repairs=1, max_actions=64,
                                       retinue_plan=plan), host)
    assert len(run.observations) == 41
    assert run.work_status == "partial"
    assert run.continuation_status["reason"] == "NO_PROGRESS"
    assert next_action(run) is None
    assert run.retinue_coverage["missing"] == []


def test_executor_failure_blocks_without_inventing_deterministic_success(plan):
    def unavailable(_action):
        raise OSError("tool unavailable")

    run = drive_teamwork(start_teamwork("Needs tools", retinue_plan=plan), unavailable)
    assert run.work_status == "blocked"
    assert run.executor == "ide"
    assert run.observations[0].summary == "EXECUTOR_FAILED: OSError"
    assert run.retinue_coverage["observed"] == []


def test_unmarked_callback_cannot_drive_an_openrouter_run(plan):
    def host(_action):
        pytest.fail("local callback dispatched as openrouter")

    with pytest.raises(ValueError, match="EXECUTOR_MISMATCH"):
        drive_teamwork(start_teamwork("Remote", executor="openrouter", retinue_plan=plan), host)


def test_marked_remote_callback_keeps_learning_proposed_only(plan):
    def host(action):
        return reply(action, worker="openrouter:fixture")

    host.execution_mode = "openrouter"
    run = drive_teamwork(start_teamwork("Remote", executor="openrouter", retinue_plan=plan), host)
    assert run.work_status == "completed"
    assert len(run.observations) == 28
    learned = next(item for item in run.observations if item.metadata.get("role_id") == "bezdomny")
    assert learned.metadata["proposed_only"] is True
    assert learned.metadata["installed_changes"] is False


def test_local_run_rejects_bound_remote_executor_before_dispatch(plan):
    def remote(_action):
        pytest.fail("remote dispatch from local run")

    remote.execution_mode = "openrouter"
    with pytest.raises(ValueError, match="EXECUTOR_MISMATCH"):
        drive_teamwork(start_teamwork("Local only", retinue_plan=plan), remote)


def test_executor_failure_retains_real_artifact_context(tmp_path, plan):
    artifact, actions = tmp_path / "source.py", []

    def host(action):
        actions.append(action)
        if action.role_id == "koroviev":
            raise OSError("review unavailable")
        if action.kind == "build":
            artifact.write_text("value = 1\n")
            return reply(action, content=artifact.read_text()).model_copy(update={
                "artifacts": {str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}})
        return reply(action)

    run = drive_teamwork(start_teamwork("Create source", retinue_plan=plan), host)
    assert actions[6].role_id == "koroviev"
    assert actions[6].artifacts == {str(artifact): hashlib.sha256(artifact.read_bytes()).hexdigest()}
    assert run.work_status == "blocked"
    assert len(run.observations) == 11
    assert run.retinue_coverage["observed"] == list(RETINUE_ROLE_ORDER[:6]) + ["bezdomny"]


def test_learning_requires_a_useful_outcome_and_keeps_original_candidate(plan):
    run = start_teamwork("Original task", retinue_plan=plan)
    for _ in range(21):
        run = observe(run, reply(next_action(run), content="Original artifact"))
    for _ in range(2):
        run = observe(run, reply(next_action(run)))
    action = next_action(run)
    assert action.role_id == "bezdomny" and action.kind == "learn"
    assert action.candidate == "Original artifact"
    assert "/auto-oe-autop" in action.instructions and "/auto-learn" in action.instructions
    blocked = observe(run, reply(action, no_change_reason=""))
    assert blocked.work_status == "blocked"
    assert blocked.retinue_coverage["missing"] == ["bezdomny"]
    completed = drive_teamwork(observe(run, reply(action)), reply)
    assert completed.work_status == "completed"
    assert completed.observations[-5].metadata["learning_stage"] == "learn"
    assert completed.observations[-2].metadata["learning_stage"] == "review"


def test_intake_contributions_reach_builder_and_do_not_force_already_fixed_repairs(plan):
    actions = []

    def host(action):
        actions.append(action)
        if action.kind == "build":
            assert "Original requirement" in action.findings
            assert [item["role_id"] for item in action.role_contributions] == list(RETINUE_ROLE_ORDER[:5])
        return reply(action, findings=("Original requirement",) if action.role_id == "begemot" else ())

    run = drive_teamwork(start_teamwork("Original task", retinue_plan=plan), host)
    assert run.work_status == "completed"
    assert len(run.observations) == 28
    assert all(action.kind != "repair" for action in actions)
    assert len(next(action for action in actions if action.kind == "learn").role_contributions) == 23


def test_action_allowance_resumption_keeps_prefix_and_binds_parent(plan):
    initial = start_teamwork("Original", retinue_plan=plan, max_actions=6)
    stopped = drive_teamwork(initial, reply)
    assert stopped.work_status == "partial"
    assert stopped.continuation_status["reason"] == "ACTION_ALLOWANCE_EXHAUSTED"
    continued = resume_teamwork(stopped, parent_state_path="retained-state.json",
        parent_state_sha256="a" * 64, reason="Grant remaining reviews and required feedback", additional_actions=28)
    assert continued.observations == stopped.observations
    assert next_action(continued).role_id == "natasha"
    complete = drive_teamwork(continued, reply)
    assert complete.work_status == "completed"
    assert complete.retinue_coverage["complete"]
    assert len(complete.observations) <= initial.max_actions + 28


def test_legacy_state_readback_preserves_pending_hash_and_cannot_resume():
    run = TeamworkRun.model_validate({"run_id": "old", "objective": "Original task"})
    wire = json.dumps(run.model_dump(mode="json", exclude={
        "learn_after_run", "retinue_plan", "acceptance_check", "provider_binding"}), sort_keys=True, separators=(",", ":"))
    assert next_action(run).action_id == hashlib.sha256(wire.encode("utf8")).hexdigest()
    assert run.retinue_coverage["status"] == "LEGACY_UNMEASURED"
    with pytest.raises(ValueError, match="LEGACY_WORKFLOW_READ_ONLY"):
        resume_teamwork(run, parent_state_path="old.json", parent_state_sha256="a" * 64,
                        reason="Do not erase the historical workflow")
