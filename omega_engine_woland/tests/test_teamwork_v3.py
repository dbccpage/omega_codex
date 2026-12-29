"""Offline controls for v3 acceptance, continuing episodes and required finish.

Synthetic typed host observations exercise the pure state machine only; native
storage and actual subprocess admission are checked by the owning host tests.
"""

import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import (
    fixture_acceptance,
    fixture_host_observation,
    role_observation,
)
from omega_engine_woland.use_cases.teamwork import (
    TeamworkRun,
    drive_teamwork,
    next_action,
    observe,
    resume_teamwork,
)
from omega_engine_woland.use_cases.teamwork_pfp import check_teamwork_reply, prepare_teamwork_turn


def fixture_dispatch(action):
    if action.communication == "host":
        return fixture_host_observation(action)
    return role_observation(action, artifacts={"pure-fixture-candidate": "f" * 64}
        if action.kind in ("build", "repair") else None)


def until(run, kind):
    while (action := next_action(run)) is not None and action.kind != kind:
        run = observe(run, fixture_dispatch(action))
    assert next_action(run).kind == kind
    return run


def new_run(**kwargs):
    return create_teamwork_run('Retained original need', historical_v3=True,
        acceptance_check=fixture_acceptance(), **kwargs)


def test_completion_requires_actual_bound_host_check_and_both_readbacks():
    run = until(new_run(), "recheck")
    assert run.continuation_status["evaluations_used"] == 0
    assert len(run.observations) == 21
    run = observe(run, fixture_dispatch(next_action(run)))
    assert next_action(run).kind == "ddc_store"
    run = observe(run, fixture_dispatch(next_action(run)))
    action = next_action(run)
    assert action.kind == "learn" and action.ddc_program
    assert run.work_status == "pending_host"
    run = observe(run, fixture_dispatch(action))
    assert next_action(run).kind == "recheck"
    run = until(run, "ddc_complete")
    assert next_action(run).kind == "ddc_complete"
    assert run.work_status != "completed"
    run = observe(run, fixture_dispatch(next_action(run)))
    assert run.work_status == "completed" and run.retinue_coverage["complete"]
    assert run.continuation_status["evaluations_used"] == 2
    assert TeamworkRun.model_validate_json(run.model_dump_json()).work_status == "completed"


@pytest.mark.parametrize("mutation", ["missing", "foreign_scope", "foreign_premises", "borrowed_pass"])
def test_shape_flags_and_unrelated_program_cannot_replace_readback(mutation):
    run = until(new_run(), "ddc_store")
    action = next_action(run)
    observed = fixture_dispatch(action)
    if mutation == "missing":
        observed = observed.model_copy(update={"ddc_program": None})
    else:
        program = observed.ddc_program
        if mutation == "foreign_scope":
            program = program.model_copy(update={"premises": {**program.premises, "initial_task_id": "other"}})
        elif mutation == "foreign_premises":
            program = program.model_copy(update={"binding": program.binding.model_copy(update={"premises_sha256": "0" * 64})})
        else:
            with pytest.raises(ValueError):
                type(program).model_validate({**program.model_dump(mode="json"), "mathematical_acceptance": "PASS"})
            return
        observed = observed.model_copy(update={"ddc_program": program})
    with pytest.raises(ValueError, match="DDC_READBACK_REQUIRED"):
        observe(run, observed)


def test_checked_bezdomny_reply_must_bind_exact_consumed_procedure():
    run = until(new_run(), "learn")
    action = next_action(run)
    turn = prepare_teamwork_turn(action)
    answer = {"summary": "A supported scoped lesson", "findings": [], "lessons": [],
        "no_change_reason": "The existing owner already covers the observation.",
        "consumed_ddc_root": "0" * 64,
        "consumed_procedure_sha256": action.ddc_program.procedure_sha256}
    raw = json.dumps({**{key: turn.binding[key] for key in ("task_id", "attempt_id", "input_sha256")},
        "answer": answer}).encode()
    observation = check_teamwork_reply(action, turn, raw, worker="offline fixture host")
    assert observation.blocked
    assert observation.metadata["failure_code"] == "DDC_CONSUMPTION_MISMATCH"
    assert observation.metadata["pfp"]["raw_reply_sha256"] == hashlib.sha256(raw).hexdigest()


@pytest.mark.parametrize("cause", ["allowance", "repair", "no_progress"])
def test_partial_finish_keeps_reason_open_findings_candidate_and_caps(cause):
    if cause == "allowance":
        run = new_run(max_actions=10)
        run = drive_teamwork(run, fixture_dispatch)
        reason = "ACTION_ALLOWANCE_EXHAUSTED"
    else:
        run = new_run(max_actions=80, max_repairs=0 if cause == "repair" else 1)
        def failing(action):
            if action.role_id == "koroviev":
                return role_observation(action, findings=("Original unresolved witness",))
            return fixture_dispatch(action)
        run = drive_teamwork(run, failing)
        reason = "REPAIR_ALLOWANCE_EXHAUSTED" if cause == "repair" else "NO_PROGRESS"
    assert run.work_status == "partial" and next_action(run) is None
    assert run.continuation_status["reason"] == reason
    assert len(run.observations) <= run.max_actions
    assert [item.metadata["role_id"] for item in run.observations[-4:]] == [
        "host_ddc_store", "bezdomny", "host_digestion", "host_ddc_complete"]
    assert run.observations[-3].metadata["consumed_ddc_root"]
    if cause != "allowance":
        assert run.continuation_status["open_findings"] == ["Original unresolved witness"]
    if cause == "allowance":
        assert run.retinue_coverage["missing"] and not run.retinue_coverage["complete"]
    stopped = run.observations[-4].ddc_program.premises
    assert stopped["artifacts"] == next(item.artifacts for item in run.observations if item.content)


def test_ten_failed_evaluations_continue_across_resumes_and_round_eleven_never_dispatches():
    run = until(new_run(max_actions=120), "recheck")
    for episode in range(1, 11):
        action = next_action(run)
        assert action.kind == "recheck" and action.evaluations_used == episode - 1
        run = observe(run, fixture_host_observation(action, blocked=True, findings=("Judge unavailable",)))
        run = drive_teamwork(run, fixture_dispatch)
        assert run.work_status == "blocked"
        assert run.continuation_status["evaluations_used"] == episode
        if episode < 10:
            run = resume_teamwork(run, parent_state_path=f"retained-{episode}.json",
                parent_state_sha256="b" * 64, reason="Retry only within retained episode ceiling")
    with pytest.raises(ValueError, match="EVALUATION_ALLOWANCE_EXHAUSTED"):
        resume_teamwork(run, parent_state_path="retained-10.json", parent_state_sha256="b" * 64,
            reason="No continuation can admit round eleven", additional_actions=100,
            additional_repairs=3)
    assert run.work_status == "blocked"
    assert run.continuation_status["reason"] == "FIXTURE_UNAVAILABLE"
    assert next_action(run) is None
    assert run.continuation_status["evaluations_used"] == 10
    assert sum(item.check is not None and item.metadata["role_id"] == "host_acceptance"
        for item in run.observations) == 0  # These were actual unavailable attempts in the pure fixture.
    assert sum(item.metadata["role_id"] == "host_acceptance" for item in run.observations) == 10


def test_resume_cannot_skip_pending_partial_finish():
    run = new_run(max_actions=4)
    assert run.work_status == "partial" and next_action(run).kind == "ddc_store"
    with pytest.raises(ValueError, match="FINISH_REQUIRED"):
        resume_teamwork(run, parent_state_path="retained.json", parent_state_sha256="b" * 64,
            reason="Do not skip learning and storage", additional_actions=30)


@pytest.mark.parametrize("policy", ["semantic_digestion_v1", "semantic_digestion_v2"])
def test_resumed_blocked_learning_stores_current_context_before_consuming_it(policy):
    run = until(new_run(max_actions=80).model_copy(update={"feedback_policy": policy}), "learn")
    action = next_action(run)
    stored = action.ddc_program
    assert stored is not None
    refused = role_observation(action, blocked=True)
    refused = refused.model_copy(update={"metadata": {
        **refused.metadata, "failure_code": "HOST_ARTIFACTS_REQUIRED"}})
    def stopped_dispatch(action):
        if action.kind == "digest":
            return fixture_host_observation(action, findings=(
                "digestion.blocked[0]:residual:HOST_ARTIFACTS_REQUIRED",
                "digestion.blocked[0]:state:blocked"))
        return fixture_dispatch(action)
    stopped = drive_teamwork(observe(run, refused), stopped_dispatch)
    assert stopped.work_status == "blocked" and next_action(stopped) is None
    retained = stopped.model_dump_json()
    continued = resume_teamwork(stopped, parent_state_path="retained-learner.json",
        parent_state_sha256=hashlib.sha256(retained.encode()).hexdigest(),
        reason="Retry the refused learner with checked host artifacts")
    assert continued.observations == stopped.observations
    assert continued.continuation_status["evaluations_used"] == stopped.continuation_status["evaluations_used"]
    assert continued.continuation_status["action_allowance"] == stopped.continuation_status["action_allowance"]
    refresh = next_action(continued)
    assert refresh.kind == "ddc_store"
    assert refresh.ddc_program is None
    fresh = fixture_dispatch(refresh)
    assert fresh.ddc_program.premises != stored.premises
    continued = observe(continued, fresh)
    retry = next_action(continued)
    assert retry.kind == "learn" and retry.ddc_program == fresh.ddc_program
    assert retry.ddc_program.binding.premises_sha256 != stored.binding.premises_sha256
    checked = fixture_dispatch(retry)
    checked = checked.model_copy(update={"metadata": {**checked.metadata, "host_artifacts_checked": True}})
    learned = observe(continued, checked)
    assert next_action(learned).kind == "recheck"
    assert drive_teamwork(learned, fixture_dispatch).work_status == "completed"
    assert stopped.model_dump_json() == retained


@pytest.mark.parametrize("checked_files,new_finding", [(False, ""), (True, "A new task counterexample")])
def test_learning_handoff_recovery_does_not_discard_unverified_or_new_findings(checked_files, new_finding):
    run = until(new_run(max_actions=80).model_copy(update={"feedback_policy": "semantic_digestion_v2"}), "learn")
    refused = role_observation(next_action(run), blocked=True)
    refused = refused.model_copy(update={"metadata": {**refused.metadata, "failure_code": "HOST_ARTIFACTS_REQUIRED"}})
    markers = ("digestion.blocked[0]:residual:HOST_ARTIFACTS_REQUIRED", "digestion.blocked[0]:state:blocked")
    stopped = drive_teamwork(observe(run, refused), lambda action:
        fixture_host_observation(action, findings=markers) if action.kind == "digest" else fixture_dispatch(action))
    continued = resume_teamwork(stopped, parent_state_path="retained-learning.json", parent_state_sha256="b" * 64,
        reason="Retry the learning readback")
    continued = observe(continued, fixture_dispatch(next_action(continued)))
    learned = role_observation(next_action(continued), findings=(new_finding,) if new_finding else ())
    learned = learned.model_copy(update={"metadata": {**learned.metadata, "host_artifacts_checked": checked_files}})
    pending = next_action(observe(continued, learned))
    assert pending.kind == "repair"
    assert set(pending.findings) == ({new_finding} if checked_files else set(markers))


def test_resumed_task_work_keeps_existing_learning_reset():
    run = until(new_run(max_actions=80).model_copy(update={"feedback_policy": "semantic_digestion_v1"}), "build")
    run = observe(run, fixture_dispatch(next_action(run)))
    assert next_action(run).kind == "review"
    stopped = drive_teamwork(observe(run, role_observation(next_action(run), blocked=True)), fixture_dispatch)
    assert any(item.ddc_program is not None for item in stopped.observations)
    continued = resume_teamwork(stopped, parent_state_path="retained-task.json",
        parent_state_sha256="b" * 64, reason="Resume the unavailable task review")
    action = next_action(continued)
    assert action.kind == "review" and action.ddc_program is None
    assert continued.observations == stopped.observations
    assert continued.continuation_status["actions_used"] == len(stopped.observations)


def test_v1_v2_retained_wire_and_meron_role_bytes_remain_readable():
    root = Path(__file__).resolve().parents[2]
    historical = root / "_ic/woland/working/meron_plain_seed_20261013_01/state.json"
    from omega_engine.moscow.operads.infrastructure.autopoiesis.git_learning import git_blob
    # The working directory was retired; replay exact historical bytes without
    # recreating it or rebasing its receipt onto a current source revision.
    raw = git_blob(root, '9149ccbeda59079e119ea0389f984e96c3bab3c1:' + historical.relative_to(root).as_posix())
    assert hashlib.sha256(raw).hexdigest() == '746a325cbe13b5c2b5d82876997a989b8d3ba5c213746a0edc49127156d7f1d3'
    run = TeamworkRun.model_validate_json(raw)
    assert run.schema_version == "omega.woland.teamwork.v2"
    assert run.work_status == "partial" and next_action(run) is None
    assert "max_evaluations" not in run.model_dump(mode="json")
    assert "episode_binding" not in run.model_dump(mode="json")
    old = TeamworkRun(run_id="retained-v1", objective="An old original task")
    wire = json.dumps(old.model_dump(mode="json", exclude={
        "learn_after_run", "retinue_plan", "acceptance_check", "provider_binding"}),
        sort_keys=True, separators=(",", ":"))
    assert next_action(old).action_id == hashlib.sha256(wire.encode()).hexdigest()
    with pytest.raises(ValueError, match="LEGACY_WORKFLOW_READ_ONLY"):
        drive_teamwork(run, fixture_dispatch)
