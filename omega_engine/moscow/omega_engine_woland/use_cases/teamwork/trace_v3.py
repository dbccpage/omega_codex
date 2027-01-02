"""Origin claim: one small workflow for IDE host steps and Python callbacks. AuthorityEffect: None.

Observations are reports from the bound executor, not checker certificates.
There is no provider discovery, tool execution, scheduler or background worker here.
"""

from __future__ import annotations

import hashlib
import json
import uuid
from collections.abc import Callable
from dataclasses import dataclass
from functools import lru_cache
from typing import Any, Literal

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    field_validator,
    model_serializer,
    model_validator,
)

from omega_engine_woland.domain.checked_reuse import BoundReuseFile, CheckedReuseResult
from omega_engine_woland.domain.ddc_program import DdcProgramBinding
from omega_engine_woland.domain.native_gate_check import (
    NativeGateCheck,
    decode_native_json,
    native_gate_summary,
    validate_native_gate_receipt,
)
from omega_engine_woland.use_cases.teamwork_schedule import RetinueSchedule, seat_decision


from .finding import changed_file_scopes, reopened_seats
from .brief import (CURRENT_TEAMWORK_VERSIONS, RETINUE_ROLE_ORDER, PRESET_CONFIGURATIONS, load_retinue_preset, FalsificationTicket, FalsificationQueue, RetinueStep, RetinuePlan, _role_ids, _seat_ids, _require_retinue_order, _retinue_stage, _operation_lookup, _validate_bound_operation, _validate_operation_binding, _validate_retinue_communication, _validate_retinue_step, _retinue_role_id, _retinue_members, _compiled_step, _compiled_steps, build_retinue_plan, TeamworkObservation, TeamworkHostObservation, TeamworkDdcProgram, IntelligenceRead, TaskCheck, HostAcceptanceRequirement, TeamworkContinuation, AttachedOperad, TeamworkBrief, OptionalToolRoute, TeamworkAction, POST_RUN_LEARNING_INSTRUCTIONS, _INSTRUCTIONS, _pop_blank_fields, _pop_named, _pop_absent_binding, _pop_historical_action_fields, _reuse_selected, _any_present, _any_missing, _reuse_binding_broken, _validate_checked_reuse, _non_string_key, _closed_artifact_schema, _validate_closed_schema, _clarification_unbound, _validate_clarification_policy, _validate_clarification_acceptance, _validate_feedback_policy_version, _validate_v2_acceptance, _validate_current_allowance, _validate_v4_workflow, _validate_retinue_workflow, _reject_legacy_native_gate, _required_role_ids, _observed_role_ids, _schedule_skips, _skipped_role_ids, _missing_role_ids, _roles_in, _APPROVAL_WORDS, _reviewer_finding_set, _host_observations, _host_finding_set, _host_check_failed, _observation_faults, _trace_fault_pair, _coverage_base, _attach_schedule_coverage, _measured_retinue_coverage, _task_identity, _open_findings, _gap_sources, _coverage_gap_names, _finish_pending, _attach_current_continuation, _continuation_record, _course, intelligence_sources, _optional_route, _f0_list, _f0_two_args, _f0_from_args, _f0_kwargs_findings, _f0_kwargs_verdict, _f0_from_kwargs, _f0_require_active, _f0_dict_faults, _f0_host_faults, _f0_text, _f0_approval, _f0_reproduced, _f0_row, _f0_split_findings, _f0_flagged, _f0_result, evaluate_f0_submission, effective_acceptance, ddc_task_premises)
from .legacy import (_indexed_points, _continuation_past_end, _require_continuation_positions, _intake_frontier, _Legacy, _legacy_cap, _legacy_resume, _legacy_block, _legacy_findings, _legacy_review_stage, _legacy_digest_stage, _legacy_learn_changed, _legacy_clear_stage, _legacy_checked, _legacy_apply, _legacy_step, _legacy_intake_block, _trace_legacy, _observation_prefix, _Retinue, _retinue_cap, _retinue_resume_reason, _retinue_resume, _retinue_bind, _retinue_block, _retinue_produced, _retinue_reviewed, _retinue_clear_recheck, _retinue_clear_learn, _retinue_clear_checked, _retinue_checked, _retinue_progress, _retinue_same_repair, _retinue_frontier_gate, _retinue_apply, _retinue_step, _retinue_result, _retinue_intake_block, _trace_retinue)

def _trace(run: TeamworkRun) -> tuple:
    if run.schema_version in CURRENT_TEAMWORK_VERSIONS:
        return _trace_v3(run)
    if run.schema_version == "omega.woland.teamwork.v2":
        return _trace_retinue(run)[:7]
    return _trace_legacy(run)


def _query_shape(run, producer) -> bool:
    if not run.brief or run.brief.clarification_policy != "strict-query-v1":
        return False
    if producer is None or len(producer.artifacts) != 1:
        return False
    return True


def _artifact_digest_matches(producer, raw: bytes) -> bool:
    digest = hashlib.sha256(raw).hexdigest()
    for value in producer.artifacts.values():
        if digest == value.removeprefix("sha256:"):
            return True
    return False


def _decode_query_candidate(run, producer, premises, check_clarification):
    if type(premises) is not dict or set(premises) != {"required_fields", "supplied_fields"}:
        return None
    raw = producer.content.encode("utf-8")
    if len(raw) > 65_536 or not _artifact_digest_matches(producer, raw):
        return None
    candidate = decode_native_json(raw)
    checked = check_clarification(candidate, seed=run.objective,
        required_fields=tuple(premises["required_fields"]), supplied_fields=premises["supplied_fields"])
    if checked.is_err:
        return None
    return candidate


def _query_candidate(run, producer):
    """A strict query can request an original check, never admit itself."""
    if not _query_shape(run, producer):
        return None
    from omega_engine_pfp.use_cases.clarification import check_clarification

    try:
        return _decode_query_candidate(run, producer, run.brief.task_premises, check_clarification)
    except (ValueError, TypeError, KeyError, UnicodeError, RecursionError):
        return None


_CAPTURE_KEYS = {"schema_version", "stdout_hex", "stderr_hex", "exit_code", "command",
                 "authority_effect", "authenticated"}


def _query_host_check(action, result, candidate) -> bool:
    check = result.check
    if candidate is None or result.blocked or result.metadata.get("execution_kind") != "host":
        return False
    if check is None or check.exit_status != 0 or check.initial_task_id != action.initial_task_id:
        return False
    return True


def _query_check_binding(action, result, producer) -> bool:
    check = result.check
    if check.source_id != action.check_source_id or check.checker_id != action.checker_id:
        return False
    if check.command != action.check_command or check.artifacts != action.artifacts:
        return False
    return producer.artifacts == action.artifacts and bool(action.check_source_paths)


def _query_capture_meta(action, capture) -> bool:
    if type(capture) is not dict or set(capture) != _CAPTURE_KEYS:
        return False
    if capture.get("schema_version") != "woland.unsigned-checker-capture.v1":
        return False
    if type(capture.get("exit_code")) is not int or capture["exit_code"] != 0:
        return False
    if capture.get("command") != list(action.check_command):
        return False
    return capture.get("authority_effect") == "None" and capture.get("authenticated") is False


def _query_capture_shape(action, result, producer, candidate) -> bool:
    if not _query_host_check(action, result, candidate):
        return False
    if not _query_check_binding(action, result, producer):
        return False
    return _query_capture_meta(action, result.metadata.get("checker_capture"))


def _capture_byte(capture, key: str):
    if type(capture[key]) is not str or len(capture[key]) > 131_072:
        return None
    value = bytes.fromhex(capture[key])
    if value.hex() != capture[key]:
        return None
    return value


def _capture_bytes(capture):
    raw = []
    for key in ("stdout_hex", "stderr_hex"):
        value = _capture_byte(capture, key)
        if value is None:
            return None
        raw.append(value)
    return raw


def _capture_streams_match(result, raw) -> bool:
    for key, value in zip(("stdout", "stderr"), raw, strict=True):
        if key in result.metadata and result.metadata[key] != value.decode("utf-8", errors="replace"):
            return False
    return True


def _query_output_head(output) -> bool:
    if type(output) is not dict or output.get("accepted") is not True:
        return False
    if output.get("outcome") != "QUERY_USER_MORE_INFO":
        return False
    return output.get("mathematical_acceptance") == "NOT_SOLVED"


def _query_output_binding(run, action, producer, candidate, output) -> bool:
    if output.get("checker_id") != action.checker_id:
        return False
    candidate_sha = hashlib.sha256(producer.content.encode("utf-8")).hexdigest()
    if output.get("candidate_sha256") != candidate_sha:
        return False
    seed = hashlib.sha256(action.objective.encode("utf-8")).hexdigest()
    if output.get("seed_sha256") != seed:
        return False
    from omega_engine_woland.use_cases.prompt_family_replay import _program_digest
    if output.get("premises_sha256") != _program_digest(run.brief.task_premises):
        return False
    if output.get("missing_fields") != candidate["missing_fields"]:
        return False
    return output.get("questions") == candidate["questions"]


def _query_output_matches(run, action, result, producer, candidate, raw) -> bool:
    digest = hashlib.sha256(raw[0] + b"\n--- stderr ---\n" + raw[1]).hexdigest()
    if digest != result.check.output_sha256:
        return False
    if not _capture_streams_match(result, raw):
        return False
    output = decode_native_json(raw[0])
    if not _query_output_head(output):
        return False
    return _query_output_binding(run, action, producer, candidate, output)


def _query_disposition_record(action, result, producer, candidate, raw) -> dict:
    check = result.check
    candidate_sha = hashlib.sha256(producer.content.encode("utf-8")).hexdigest()
    return {"policy": "strict-query-v1", "outcome": "QUERY_USER_MORE_INFO",
        "mathematical_acceptance": "NOT_SOLVED", "candidate_sha256": candidate_sha,
        "checker_id": check.checker_id, "check_source_id": check.source_id,
        "checker_output_sha256": check.output_sha256, "checker_stdout_sha256": hashlib.sha256(raw[0]).hexdigest(),
        "missing_fields": candidate["missing_fields"], "questions": candidate["questions"],
        "findings_disposition": "ADVISORY_UNRESOLVED", "authority_effect": "None"}


def _checked_query_body(run, action, result, producer, candidate):
    raw = _capture_bytes(result.metadata.get("checker_capture"))
    if raw is None:
        return None
    if not _query_output_matches(run, action, result, producer, candidate, raw):
        return None
    return _query_disposition_record(action, result, producer, candidate, raw)


def _checked_query_disposition(run, action, result, producer):
    """Recognize an exact bound original-check capture, not a role's query claim."""
    candidate = _query_candidate(run, producer)
    if not _query_capture_shape(action, result, producer, candidate):
        return None
    try:
        return _checked_query_body(run, action, result, producer, candidate)
    except (ValueError, TypeError, KeyError, UnicodeError, RecursionError):
        return None


def _v3_final_diagnostics(run: TeamworkRun) -> str:
    if run.schema_version == "omega.woland.teamwork.v4":
        return "native_finish"
    return "finish_complete"


def _v3_semantic_finish(run: TeamworkRun, final_diagnostics: str) -> str:
    if run.feedback_policy:
        return "finish_digest"
    return final_diagnostics


def _pending_plan(state):
    step = state.plan.steps[state.cursor]
    return step.kind, (step.role_id, step.phase, step.communication)


def _pending_repair(state):
    return "repair", ("margarita", "repair", "pfp")


def _pending_recheck(state):
    return "recheck", ("host_acceptance", "recheck", "host")


def _pending_digest(state):
    return "digest", ("host_digestion", "digest", "host")


def _pending_learning_review(state):
    return "review", ("koroviev", "learning_review", "pfp")


def _pending_store(state):
    return "ddc_store", ("host_ddc_store", "ddc_store", "host")


def _pending_learn(state):
    phase = "learning"
    if state.mode == "learning_correction":
        phase = "learning_correction"
    return "learn", ("bezdomny", phase, "pfp")


def _pending_complete(state):
    return "ddc_complete", ("host_ddc_complete", "ddc_complete", "host")


_V3_PENDING = {
    "plan": _pending_plan,
    "review_repair": _pending_plan,
    "repair": _pending_repair,
    "recheck": _pending_recheck,
    "learn_recheck": _pending_recheck,
    "digest": _pending_digest,
    "learn_digest": _pending_digest,
    "finish_digest": _pending_digest,
    "learning_review": _pending_learning_review,
    "corrected_learning_review": _pending_learning_review,
    "finish_store": _pending_store,
    "learning_correction_store": _pending_store,
    "finish_learn": _pending_learn,
    "learning_correction": _pending_learn,
    "finish_complete": _pending_complete,
}


def _v3_pending(state):
    chosen = _V3_PENDING.get(state.mode)
    if chosen is not None:
        return chosen(state)
    if state.mode.startswith("native_"):
        return "native_gates", ("host_native_gates", state.mode, "host")
    if state.stopped_status:
        return state.stopped_status, ("", "", "host")
    return "completed", ("", "", "host")


def _v3_after_learning(state) -> str:
    if state.mode == "native_finish":
        return "finish_complete"
    if state.mode == "finish_digest":
        return state.final_diagnostics
    return state.semantic_finish


def _v3_stopped_mode(state, finish: bool) -> str:
    if not finish:
        return "terminal"
    if not state.learning_done:
        return "finish_store"
    return _v3_after_learning(state)


class _V3:
    def __init__(self, run: TeamworkRun, plan: RetinuePlan) -> None:
        self.plan = plan
        self.repair_limit = run.max_repairs
        self.action_limit = run.max_actions
        self.mode = "plan"
        self.cursor = 0
        self.repairs = 0
        self.evaluations = 0
        self.producer = None
        self.program = None
        self.learning_done = False
        self.review_learning = run.feedback_policy == "semantic_digestion_v2"
        self.semantic_review_pending = self.review_learning
        self.correction_pending = False
        self.reuse_native = False
        self.query_disposition = None
        self.advisory_frontier: tuple[str, ...] = ()
        self.final_diagnostics = _v3_final_diagnostics(run)
        self.semantic_finish = _v3_semantic_finish(run, self.final_diagnostics)
        self.source_bound = run.intelligence is not None
        self.reason = ""
        self.stopped_status = ""
        self.resume_stage = None
        self.resume_mode = "plan"
        self.resume_cursor = 0
        self.retrying_learning_handoff = False
        self.handoff_markers: set[str] = set()
        self.frontier = _intake_frontier(run)
        self.artifacts: dict[str, str] = {}
        self.repair_frontier = ()
        self.repair_before: dict = {}
        self.repair_candidate = ""
        self.attempted_routes: set[str] = set()
        self.schedule = plan.schedule
        self.clean_streak = 0
        self.cohort_index = 0
        self.cohort_finders: set[str] = set()
        self.scoped_repairs = run.repair_scope_policy == "finding_scope_v1"
        # check_first_v1 (W-03): the review lap a precheck interrupted, and the candidate
        # a passed precheck checked, so an unchanged candidate is not checked twice.
        self.check_first = run.check_order_policy == "check_first_v1"
        self.prechecking = False
        self.lap: tuple[str, int, tuple[str, ...]] | None = None
        self.checked: tuple[str, dict[str, str]] | None = None
        # retry_invalid_reply_v1 (W-01): PFP attempts spent on the current seat's rejected replies.
        self.reply_retry = run.reply_retry_policy == "retry_invalid_reply_v1"
        self.reply_rejections = 0
        # (seat, claim, scope): findings raised in this cohort, and findings carried open
        # from earlier cohorts because no repair touched their scope and their seat has
        # not reviewed since. Both stay empty for an unversioned history.
        self.cohort_findings: list[tuple[str, str, Any]] = []
        self.carried: list[tuple[str, str, Any]] = []
        self.prior_finders: frozenset[str] = frozenset()
        self.in_repair_cohort = False
        self.schedule_skips: list[dict[str, Any]] = []
        self.failures_reproduced = 0
        self.false_alarms = 0
        self.candidate_reviewer_claims: list[str] = []
        self.points = _indexed_points(run)
        self.stage = ""
        self.descriptor = ("", "", "host")

    def pending(self):
        return _v3_pending(self)

    def stop(self, code, status="partial", *, finish=True) -> None:
        if not self.stopped_status:
            self.resume_mode, self.resume_cursor = self.mode, self.cursor
            self.resume_stage = self.pending()[0]
            self.reason, self.stopped_status = code, status
        self.mode = _v3_stopped_mode(self, finish)

    def advance(self, position: int) -> int:
        """Move past seats the schedule skips here, recording each skip and its reason."""
        while self.schedule is not None and position < 21:
            role = self.plan.steps[position].role_id
            why = seat_decision(self.schedule, role, clean_streak=self.clean_streak,
                cohort_has_findings=bool(self.frontier), repair_cohort=self.in_repair_cohort,
                prior_finders=self.prior_finders)
            if why is None:
                break
            self.schedule_skips.append({"role_id": role, "reason": why, "cohort": self.cohort_index})
            position += 1
        return position


_V3_EVAL_MODES = ("plan", "review_repair", "repair", "recheck", "digest",
                  "native_intake", "native_pre", "native_post")
_V3_LEARN_MODES = ("learn_recheck", "learn_digest", "native_learn_pre", "native_learn_post",
                   "learning_review", "corrected_learning_review", "learning_correction_store",
                   "learning_correction")


def _v3_eval_finish_actions(state: _V3, run: TeamworkRun) -> int:
    finish_actions = 1
    if run.schema_version == "omega.woland.teamwork.v4":
        finish_actions = 2
    finish_actions += bool(run.feedback_policy)
    if not state.learning_done:
        finish_actions += 2
    return finish_actions


def _v3_allow_eval(state: _V3, run: TeamworkRun, index: int) -> None:
    finish_actions = _v3_eval_finish_actions(state, run)
    if index >= state.action_limit - finish_actions:
        state.stop("ACTION_ALLOWANCE_EXHAUSTED")
        return
    if state.stage == "repair" and state.repairs >= state.repair_limit:
        state.stop("REPAIR_ALLOWANCE_EXHAUSTED")
        return
    if state.stage == "recheck" and state.evaluations >= run.max_evaluations:
        state.stop("EVALUATION_ALLOWANCE_EXHAUSTED")


def _v3_learn_finish_actions(state: _V3, run: TeamworkRun) -> int:
    finish_actions = 1
    if run.schema_version == "omega.woland.teamwork.v4":
        finish_actions = 2
    if run.feedback_policy:
        finish_actions += 1
    if state.mode == "learning_correction_store":
        finish_actions += 1
    return finish_actions


def _v3_learn_action_stop(state: _V3, run: TeamworkRun) -> None:
    if run.feedback_policy or run.schema_version == "omega.woland.teamwork.v4":
        state.stop("ACTION_ALLOWANCE_EXHAUSTED")
        return
    state.stop("ACTION_ALLOWANCE_EXHAUSTED", finish=False)
    state.mode = "finish_complete"


def _v3_learn_eval_stop(state: _V3, run: TeamworkRun) -> None:
    if run.feedback_policy:
        state.stop("EVALUATION_ALLOWANCE_EXHAUSTED")
        return
    state.stop("EVALUATION_ALLOWANCE_EXHAUSTED", finish=False)
    state.mode = state.final_diagnostics


def _v3_allow_learn(state: _V3, run: TeamworkRun, index: int) -> None:
    finish_actions = _v3_learn_finish_actions(state, run)
    if index >= state.action_limit - finish_actions:
        _v3_learn_action_stop(state, run)
        return
    if state.stage == "recheck" and state.evaluations >= run.max_evaluations:
        _v3_learn_eval_stop(state, run)
        return
    if state.mode == "learning_correction_store" and state.repairs >= state.repair_limit:
        state.stop("REPAIR_ALLOWANCE_EXHAUSTED")


def _v3_allowance(state: _V3, run: TeamworkRun, index: int) -> None:
    if state.mode in _V3_EVAL_MODES:
        _v3_allow_eval(state, run, index)
        return
    if state.mode in _V3_LEARN_MODES:
        _v3_allow_learn(state, run, index)


def _v3_resume_learning(state: _V3) -> None:
    if state.mode in ("finish_learn", "learning_correction"):
        if state.mode == "learning_correction":
            state.mode = "learning_correction_store"
        else:
            state.mode = "finish_store"
        state.program = None
        return
    if state.review_learning and state.learning_done:
        return
    state.program = None
    state.learning_done = False


def _v3_resume_point(state: _V3, index: int) -> None:
    if index not in state.points:
        return
    point = state.points[index]
    if state.mode != "terminal" or not state.stopped_status or state.resume_stage is None:
        raise ValueError("CONTINUATION_POSITION_INVALID: finish stopped work before resuming")
    state.repair_limit += point.additional_repairs
    state.action_limit += point.additional_actions
    state.mode, state.cursor = state.resume_mode, state.resume_cursor
    state.retrying_learning_handoff = (
        state.mode in ("finish_learn", "learning_correction") and state.reason == "HOST_ARTIFACTS_REQUIRED")
    state.reason, state.stopped_status = "", ""
    _v3_resume_learning(state)


def _v3_context(state: _V3) -> dict:
    context = {"stopped_status": state.stopped_status, "evaluations_used": state.evaluations,
               "ddc_program": state.program, "semantic_review_pending": state.semantic_review_pending,
               "stopped_reason": state.reason}
    if state.query_disposition is not None:
        context["clarification_context"] = {
            **state.query_disposition, "advisory_findings": list(state.advisory_frontier)}
    return context


def _v3_bind(state: _V3, run: TeamworkRun, index: int):
    prefix = _observation_prefix(run, index)
    action = _make_action(prefix, state.stage, state.producer, state.frontier, state.descriptor,
        v3_context=_v3_context(state))
    result = run.observations[index]
    _validate_retinue_observation(action, result)
    _validate_action_result(run, action, result)
    return action, result, dict(state.artifacts)


def _v3_spend(state: _V3) -> None:
    if state.stage == "recheck":
        state.evaluations += 1  # Failed and unavailable host evaluations are episodes too.
    if state.stage == "repair":
        state.repairs += 1
        state.repair_frontier, state.repair_before = state.frontier, dict(state.artifacts)
        state.repair_candidate = state.producer.content if state.producer else ""
    if state.mode == "learning_correction":
        state.repairs += 1  # Prose correction shares the original repair allowance.


def _v3_route(action: TeamworkAction, stage: str, result: TeamworkObservation):
    if action.communication != "pfp" or stage not in ("build", "review", "repair"):
        return None
    if action.phase == "learning_review":
        return None
    return _optional_route(result)


def _v3_take_route(state: _V3, action: TeamworkAction, result: TeamworkObservation) -> bool:
    route = _v3_route(action, state.stage, result)
    if not route:
        return False
    state.frontier = tuple(sorted({*state.frontier, *result.findings}))
    route_key = route.model_dump_json()
    if route_key in state.attempted_routes:
        state.stop("NO_PROGRESS")
    else:
        state.attempted_routes.add(route_key)
    return True


def _v3_blocked_destination(state: _V3) -> str:
    if state.mode == "finish_digest":
        return state.final_diagnostics
    return "finish_complete"


def _v3_on_blocked(state: _V3, result: TeamworkObservation) -> None:
    state.frontier = tuple(sorted({*state.frontier, *result.findings}))
    code = str(result.metadata.get("failure_code", "REQUIRED_ACTION_UNAVAILABLE"))
    if state.mode in ("finish_learn", "learning_correction"):
        state.handoff_markers.clear()
        if not state.stopped_status:
            state.stop(code, "blocked", finish=False)
        state.mode = state.semantic_finish
        return
    if state.mode in ("finish_store", "learning_correction_store", "finish_complete"):
        state.stop(code, "blocked", finish=False)
        return
    if state.mode in ("finish_digest", "native_finish"):
        destination = _v3_blocked_destination(state)
        state.stop(code, "blocked", finish=False)
        state.mode = destination
        return
    state.stop(code, "blocked")


def _v3_produced(state: _V3, result: TeamworkObservation, previous: dict | None = None) -> None:
    state.producer = result
    state.query_disposition, state.advisory_frontier = None, ()
    state.mode, state.cursor = ("review_repair", 6)
    if state.stage == "build":
        state.mode, state.cursor = ("plan", 6)
    if state.scoped_repairs:
        _v3_scope_repair_cohort(state, previous or {})
    else:
        # Unversioned history: narrow a repair cohort only when reviewers raised the
        # findings it answers; a repair after a failed host check or learning findings
        # reruns every scheduled reviewer.
        state.frontier = ()
        state.in_repair_cohort = state.stage == "repair" and bool(state.cohort_finders)
        state.prior_finders = frozenset(state.cohort_finders) if state.in_repair_cohort else frozenset()
        state.cohort_findings = []
    state.cohort_finders, state.clean_streak = set(), 0
    state.cohort_index += 1
    state.cursor = state.advance(state.cursor)


def _v3_scope_repair_cohort(state: _V3, previous: dict) -> None:
    """finding_scope_v1 (review F11): a repair reruns only the seats whose scopes it meets.

    A seat it does not reach keeps its findings open (carried) until it reviews again; a
    plain string finding is task-scoped, so it always reruns, and an unknown repair scope
    reruns every finder.
    """
    findings = [*state.carried, *state.cohort_findings]
    state.in_repair_cohort = state.stage == "repair" and bool(findings)
    state.prior_finders, carried = frozenset(), []
    if state.in_repair_cohort:
        touched = changed_file_scopes(previous, state.artifacts)
        state.prior_finders = frozenset(reopened_seats(
            [(seat, scope) for seat, _claim, scope in findings], touched))
        carried = [item for item in findings if item[0] not in state.prior_finders]
    state.carried, state.cohort_findings = carried, []
    state.frontier = tuple(sorted({claim for _seat, claim, _scope in carried}))


def _v3_release_carried(state: _V3, role: str) -> None:
    """A seat that reviews again answers for its carried findings itself (review of #1641, P2).

    Its carried claims leave the frontier unless another open finding states the same claim;
    whatever it raises now enters as this cohort's own finding.
    """
    released = [item for item in state.carried if item[0] == role]
    if not released:
        return
    state.carried = [item for item in state.carried if item[0] != role]
    still_open = {claim for _seat, claim, _scope in (*state.carried, *state.cohort_findings)}
    gone = {claim for _seat, claim, _scope in released} - still_open
    state.frontier = tuple(item for item in state.frontier if item not in gone)


def _v3_after_build(state: _V3, run: TeamworkRun, action, result, previous):
    _v3_produced(state, result, previous)
    if state.check_first and _query_candidate(run, state.producer) is None:
        # W-03: the free host check runs before any paid review of this candidate.
        state.lap, state.prechecking = (state.mode, state.cursor, state.frontier), True
        state.mode = "native_pre" if run.schema_version == "omega.woland.teamwork.v4" else "recheck"
    return None


def _v3_candidate(state: _V3) -> tuple[str, dict[str, str]]:
    return (state.producer.content if state.producer else ""), dict(state.artifacts)


def _v3_resume_lap(state: _V3) -> None:
    """A passed precheck: the interrupted review lap starts, its frontier restored."""
    state.mode, state.cursor, state.frontier = state.lap
    state.prechecking, state.lap, state.checked = False, None, _v3_candidate(state)


def _v3_checked_unchanged(state: _V3, run: TeamworkRun) -> bool:
    return (state.check_first and state.checked is not None
            and _query_candidate(run, state.producer) is None and state.checked == _v3_candidate(state))


def _v3_corrected_mode(state: _V3, run: TeamworkRun) -> str:
    if state.reuse_native:
        return "learn_recheck"
    if run.schema_version == "omega.woland.teamwork.v4":
        return "native_learn_pre"
    return "learn_recheck"


def _v3_learning_review(state: _V3, run: TeamworkRun, result: TeamworkObservation) -> None:
    if state.query_disposition is not None:
        # This opt-in disposition closes the checked question workflow,
        # not its external inputs or disputed learning claims.
        state.advisory_frontier = tuple(sorted({*state.advisory_frontier, *state.frontier, *result.findings}))
        state.frontier = state.advisory_frontier
        state.semantic_review_pending = bool(state.advisory_frontier)
        state.mode = "finish_complete"
        return
    # Only an actual review can discharge findings about learning.
    # Original-task acceptance cannot erase these advisory findings.
    state.frontier = tuple(sorted(set(result.findings)))
    state.semantic_review_pending = bool(state.frontier)
    if state.frontier:
        state.correction_pending = True
        state.mode = "learning_correction_store"
        if state.repairs >= state.repair_limit:
            state.stop("REPAIR_ALLOWANCE_EXHAUSTED")
        return
    if state.mode == "corrected_learning_review":
        state.semantic_review_pending = True  # Review the resulting digestion too.
        state.mode = _v3_corrected_mode(state, run)
        return
    state.mode = "finish_complete"


def _v3_check_claim_digest(state: _V3, result: TeamworkObservation) -> None:
    claimed_digest = result.metadata.get("candidate_digest")
    if claimed_digest is None:
        return
    active_digest = hashlib.sha256((state.producer.content if state.producer else "").encode("utf-8")).hexdigest()
    if claimed_digest != active_digest:
        raise ValueError(
            f"STALE_CANDIDATE_DIGEST: claim references {claimed_digest}, active is {active_digest}"
        )


def _cohort_clean_findings(result: TeamworkObservation) -> list[str]:
    if result.metadata.get("approval"):
        return []
    cleaned = []
    for finding in result.findings:
        text = finding.strip()
        if text.lower() not in _APPROVAL_WORDS:
            cleaned.append(text)
    return cleaned


def _v3_note_clean(state: _V3, result: TeamworkObservation, clean: list[str]) -> None:
    role = str(result.metadata.get("role_id", ""))
    _v3_release_carried(state, role)
    state.frontier = tuple(sorted({*state.frontier, *clean}))
    state.cursor += 1
    if not clean:
        state.clean_streak += 1
        return
    state.clean_streak = 0
    state.cohort_finders.add(role)
    if state.scoped_repairs:
        kept = set(clean)
        state.cohort_findings.extend((role, record.claim.strip(), record.scope)
                                     for record in result.typed_findings if record.claim.strip() in kept)
    state.candidate_reviewer_claims.extend(clean)


def _v3_same_repair(state: _V3) -> bool:
    if state.repair_frontier != state.frontier or state.artifacts != state.repair_before:
        return False
    current = state.producer.content if state.producer else ""
    return current == state.repair_candidate


def _v3_cohort_done(state: _V3, run: TeamworkRun) -> None:
    if not state.frontier and _v3_checked_unchanged(state, run):
        # W-03: reviews do not change bytes; the candidate already passed its host checks.
        if run.schema_version == "omega.woland.teamwork.v4":
            state.mode = _v3_native_post(state)
        else:
            _v3_after_recheck_mode(state, run, False)
        return
    if not state.frontier or _query_candidate(run, state.producer) is not None:
        state.mode = "recheck"
        if run.schema_version == "omega.woland.teamwork.v4":
            state.mode = "native_pre"
        return
    state.mode = "repair"
    if _v3_same_repair(state):
        state.stop("NO_PROGRESS")
        return
    if state.repairs >= state.repair_limit:
        state.stop("REPAIR_ALLOWANCE_EXHAUSTED")


def _v3_after_cohort_review(state: _V3, run: TeamworkRun, result: TeamworkObservation):
    _v3_check_claim_digest(state, result)
    _v3_note_clean(state, result, _cohort_clean_findings(result))
    if run.schema_version == "omega.woland.teamwork.v4" and state.cursor == 1:
        state.mode = "native_intake"
        return "continue"
    state.cursor = state.advance(state.cursor)
    if state.cursor < 21:
        return "continue"
    _v3_cohort_done(state, run)
    return None


def _v3_after_review(state: _V3, run: TeamworkRun, action, result, previous):
    if state.mode in ("learning_review", "corrected_learning_review"):
        _v3_learning_review(state, run, result)
        return "continue"
    return _v3_after_cohort_review(state, run, result)


def _claim_overlaps(claim: str, host_finding_set: set) -> bool:
    if claim in host_finding_set:
        return True
    for finding in host_finding_set:
        if claim in finding:
            return True
    return False


def _matching_claims(claims: list[str], host_finding_set: set) -> set:
    if not host_finding_set:
        return set(claims)
    matched = set()
    for claim in claims:
        if _claim_overlaps(claim, host_finding_set):
            matched.add(claim)
    return matched


def _v3_account_host_failed(state: _V3, result: TeamworkObservation) -> None:
    if not state.candidate_reviewer_claims:
        return
    matching = _matching_claims(state.candidate_reviewer_claims, set(result.findings))
    state.failures_reproduced += len(matching)
    state.false_alarms += len(set(state.candidate_reviewer_claims) - matching)
    state.candidate_reviewer_claims.clear()


def _v3_host_failed(result: TeamworkObservation) -> bool:
    if result.findings:
        return True
    return result.check is not None and result.check.exit_status != 0


def _v3_account_recheck(state: _V3, result: TeamworkObservation) -> None:
    if _v3_host_failed(result):
        _v3_account_host_failed(state, result)
        return
    if not state.candidate_reviewer_claims:
        return
    state.false_alarms += len(set(state.candidate_reviewer_claims))
    state.candidate_reviewer_claims.clear()


def _handoff_entry(finding: str):
    entry, _, code = finding.partition(":residual:")
    if code != "HOST_ARTIFACTS_REQUIRED":
        return None
    if not entry.startswith("digestion.blocked[") or not entry.endswith("]"):
        return None
    if not entry[len("digestion.blocked["):-1].isdigit():
        return None
    return entry


def _other_residual(result: TeamworkObservation, entry: str, finding: str) -> bool:
    prefix = entry + ":residual:"
    for item in result.findings:
        if item.startswith(prefix) and item != finding:
            return True
    return False


def _collect_handoff(state: _V3, result: TeamworkObservation) -> None:
    for finding in result.findings:
        entry = _handoff_entry(finding)
        if entry is None:
            continue
        state.handoff_markers.add(finding)
        state_marker = entry + ":state:blocked"
        if state_marker in result.findings and not _other_residual(result, entry, finding):
            state.handoff_markers.add(state_marker)


def _v3_finish_digest(state: _V3, result: TeamworkObservation) -> None:
    if (state.reason == "HOST_ARTIFACTS_REQUIRED"
            and state.resume_mode in ("finish_learn", "learning_correction")):
        # Remember only this stopped finish's host-derived handoff
        # markers. Other residuals and later model findings stay open.
        _collect_handoff(state, result)
    state.frontier = tuple(sorted({*state.frontier, *result.findings}))
    if state.query_disposition is not None:
        state.advisory_frontier = state.frontier
    state.mode = state.final_diagnostics


def _v3_merge_advisory(state: _V3, result: TeamworkObservation) -> None:
    state.advisory_frontier = tuple(sorted({*state.advisory_frontier, *state.frontier, *result.findings}))
    state.frontier = state.advisory_frontier


def _v3_keep_digest_query(state: _V3, previous: dict) -> bool:
    if state.query_disposition is None or state.stage != "digest":
        return False
    return state.artifacts == previous


def _v3_apply_checked(state: _V3, result: TeamworkObservation, checked) -> None:
    state.query_disposition = checked
    _v3_merge_advisory(state, result)


def _v3_reject_unchecked_query(state: _V3, result: TeamworkObservation) -> None:
    # An empty success summary or forged capture cannot use the
    # preliminary query route to discard the review frontier.
    state.query_disposition = None
    state.frontier = tuple(sorted({*state.frontier, *result.findings,
        "Strict query disposition requires the bound original checker capture."}))


def _v3_apply_query(state: _V3, run: TeamworkRun, action, result, previous) -> bool:
    after_learning = state.mode in ("learn_recheck", "learn_digest")
    checked = None
    if state.stage == "recheck":
        checked = _checked_query_disposition(run, action, result, state.producer)
    if checked is not None:
        _v3_apply_checked(state, result, checked)
        return after_learning
    if _v3_keep_digest_query(state, previous):
        _v3_merge_advisory(state, result)
        return after_learning
    if state.stage == "recheck" and _query_candidate(run, state.producer) is not None:
        _v3_reject_unchecked_query(state, result)
        return after_learning
    state.query_disposition = None
    state.frontier = tuple(sorted(set(result.findings)))
    return after_learning


def _v3_store_or_review(state: _V3, after_learning: bool) -> str:
    if after_learning or state.learning_done:
        if state.review_learning:
            return "learning_review"
        return "finish_complete"
    return "finish_store"


def _v3_enter_repair(state: _V3) -> None:
    state.mode = "repair"
    if state.repairs >= state.repair_limit:
        state.stop("REPAIR_ALLOWANCE_EXHAUSTED")


def _v3_native_recheck_mode(after_learning: bool) -> str:
    if after_learning:
        return "native_learn_post"
    return "native_post"


def _v3_source_recheck_mode(after_learning: bool) -> str:
    if after_learning:
        return "learn_digest"
    return "digest"


def _v3_after_recheck_mode(state: _V3, run: TeamworkRun, after_learning: bool) -> None:
    if run.schema_version == "omega.woland.teamwork.v4" and not (after_learning and state.reuse_native):
        state.mode = _v3_native_recheck_mode(after_learning)
        return
    if state.source_bound:
        state.mode = _v3_source_recheck_mode(after_learning)
        return
    state.mode = _v3_store_or_review(state, after_learning)


def _v3_after_query(state: _V3, run: TeamworkRun, after_learning: bool) -> None:
    if state.prechecking and state.stage == "recheck":
        if state.frontier and state.query_disposition is None:
            state.prechecking, state.lap = False, None
            _v3_enter_repair(state)  # W-03: a failed check goes to repair before review.
        elif run.schema_version == "omega.woland.teamwork.v4":
            state.mode = "native_post"
        else:
            _v3_resume_lap(state)
        return
    if state.frontier and state.query_disposition is None:
        _v3_enter_repair(state)
        return
    if state.stage != "recheck":
        state.mode = _v3_store_or_review(state, after_learning)
        return
    _v3_after_recheck_mode(state, run, after_learning)


def _v3_after_recheck_or_digest(state: _V3, run: TeamworkRun, action, result, previous):
    if state.stage == "recheck":
        _v3_account_recheck(state, result)
    if state.mode == "finish_digest":
        _v3_finish_digest(state, result)
        return "continue"
    _v3_after_query(state, run, _v3_apply_query(state, run, action, result, previous))
    return None


def _v3_store_mode(state: _V3) -> None:
    if state.mode == "learning_correction_store":
        state.mode = "learning_correction"
        return
    state.mode = "finish_learn"


def _v3_after_store(state: _V3, run: TeamworkRun, action, result, previous):
    state.program = result.ddc_program
    if result.intelligence:
        state.source_bound = True
        if result.intelligence.coverage_gaps and not state.stopped_status:
            state.reason, state.stopped_status = "INTAKE_COVERAGE_OPEN", "blocked"
            state.resume_stage = "digest"
    _v3_store_mode(state)
    return None


def _v3_clear_handoff(state: _V3, result: TeamworkObservation) -> None:
    if state.retrying_learning_handoff and result.metadata.get("host_artifacts_checked") is True:
        state.frontier = tuple(item for item in state.frontier if item not in state.handoff_markers)
    state.retrying_learning_handoff = False


def _v3_learn_query(state: _V3, changed: bool) -> None:
    if state.query_disposition is None:
        return
    if changed:
        state.query_disposition = None
        return
    state.advisory_frontier = tuple(sorted({*state.advisory_frontier, *state.frontier}))


def _v3_learn_follow(run: TeamworkRun, changed: bool) -> str:
    follow = bool(changed or run.feedback_policy)
    if run.schema_version != "omega.woland.teamwork.v4":
        if follow:
            return "learn_recheck"
        return "finish_complete"
    if follow:
        return "native_learn_pre"
    return "native_finish"


def _v3_learn_next(state: _V3, run: TeamworkRun, changed: bool) -> None:
    if state.stopped_status:
        state.mode = state.semantic_finish
        return
    if state.mode == "learning_correction":
        # Keep the prior finding until Koroviev actually reads this reply.
        # Unchanged candidates retain their independently checked native scope.
        state.reuse_native = not changed
        state.correction_pending = False
        state.mode = "corrected_learning_review"
        return
    if state.frontier and state.query_disposition is None:
        state.mode = "repair"
        if state.repairs >= state.repair_limit:
            state.stop("REPAIR_ALLOWANCE_EXHAUSTED")
        return
    state.reuse_native = False
    state.mode = _v3_learn_follow(run, changed)


def _v3_after_learn(state: _V3, run: TeamworkRun, action, result, previous):
    state.learning_done = True
    _v3_clear_handoff(state, result)
    state.frontier = tuple(sorted({*state.frontier, *result.findings}))
    changed = bool(result.metadata.get("changed_paths")) or state.artifacts != previous
    _v3_learn_query(state, changed)
    _v3_learn_next(state, run, changed)
    return None


def _v3_native_post(state: _V3) -> str:
    if state.source_bound:
        return "digest"
    return "finish_store"


def _v3_native_learn_post(state: _V3) -> str:
    if state.source_bound:
        return "learn_digest"
    if state.review_learning:
        return "learning_review"
    return "finish_complete"


def _v3_native_plan(state: _V3) -> str:
    return "plan"


def _v3_native_recheck(state: _V3) -> str:
    return "recheck"


def _v3_native_learn_recheck(state: _V3) -> str:
    return "learn_recheck"


def _v3_native_finish(state: _V3) -> str:
    return "finish_complete"


_V3_NATIVE = {
    "native_intake": _v3_native_plan,
    "native_pre": _v3_native_recheck,
    "native_learn_pre": _v3_native_learn_recheck,
    "native_post": _v3_native_post,
    "native_learn_post": _v3_native_learn_post,
    "native_finish": _v3_native_finish,
}


def _v3_after_native(state: _V3, run: TeamworkRun, action, result, previous):
    if state.prechecking and state.mode == "native_post":
        _v3_resume_lap(state)
        return None
    chosen = _V3_NATIVE.get(state.mode)
    if chosen is not None:
        state.mode = chosen(state)
    return None


def _v3_after_complete(state: _V3, run: TeamworkRun, action, result, previous):
    state.mode = "terminal"
    return None


_V3_STAGE = {
    "build": _v3_after_build,
    "repair": _v3_after_build,
    "review": _v3_after_review,
    "recheck": _v3_after_recheck_or_digest,
    "digest": _v3_after_recheck_or_digest,
    "ddc_store": _v3_after_store,
    "learn": _v3_after_learn,
    "native_gates": _v3_after_native,
    "ddc_complete": _v3_after_complete,
}


def _v3_apply_stage(state: _V3, run: TeamworkRun, action, result, previous):
    handler = _V3_STAGE.get(state.stage)
    if handler is None:
        return None
    return handler(state, run, action, result, previous)


_RETRYABLE_REPLY_CODES = frozenset(
    {"PFP_TASK_ENVELOPE", "MALFORMED_REVIEW", "MALFORMED_LEARNING", "FINDING_INVALID"})
_PFP_ATTEMPTS = 4  # attempt ids :0 to :3


def _v3_retry_reply(state: _V3, action, result: TeamworkObservation) -> bool:
    """W-01: a rejected model reply asks the same seat again until four PFP attempts are spent.

    A remote executor retries inside one action and reports the attempt it reached, so
    its attempts count too; the run never spends more than four on one seat's turn.
    """
    if not (state.reply_retry and result.blocked and action.communication == "pfp"
            and state.mode in ("plan", "review_repair", "repair")
            and result.metadata.get("failure_code") in _RETRYABLE_REPLY_CODES):
        state.reply_rejections = 0
        return False
    attempt = result.metadata.get("pfp_attempt")
    spent = state.reply_rejections + (attempt + 1 if type(attempt) is int and 0 <= attempt < _PFP_ATTEMPTS
                                      else _PFP_ATTEMPTS)
    if spent >= _PFP_ATTEMPTS:
        state.reply_rejections = 0
        return False
    state.reply_rejections = spent
    return True


def _v3_observe(state: _V3, run: TeamworkRun, index: int):
    action, result, previous = _v3_bind(state, run, index)
    if _v3_retry_reply(state, action, result):
        return None
    _v3_spend(state)
    state.artifacts.update(result.artifacts)
    if _v3_take_route(state, action, result):
        return None
    if result.blocked:
        _v3_on_blocked(state, result)
        return None
    state.attempted_routes.clear()
    return _v3_apply_stage(state, run, action, result, previous)


def _v3_step(state: _V3, run: TeamworkRun, index: int, prefixes: list | None = None) -> bool:
    _v3_resume_point(state, index)
    state.stage, state.descriptor = state.pending()
    _v3_allowance(state, run, index)
    state.stage, state.descriptor = state.pending()
    if prefixes is not None:
        # The state here is exactly what a replay of observations[:index] ends with.
        prefixes.append(_v3_result(state))
    if index == len(run.observations):
        return True
    if state.mode == "terminal" or index >= state.action_limit:
        raise ValueError("TERMINAL_RUN: no observations beyond the retained cap or finish")
    _v3_observe(state, run, index)
    return False


def _v3_result(state: _V3) -> tuple:
    extra = {"stopped_status": state.stopped_status,
        "evaluations_used": state.evaluations, "ddc_program": state.program,
        "semantic_review_pending": state.semantic_review_pending or state.correction_pending,
        "failures_reproduced": state.failures_reproduced,
        "false_alarms": state.false_alarms}
    if state.query_disposition is not None:
        extra["clarification_context"] = {
            **state.query_disposition, "advisory_findings": list(state.advisory_frontier)}
    if state.schedule is not None:
        extra["schedule_skips"] = list(state.schedule_skips)
    return (state.stage, state.producer, state.repairs, (state.repair_limit, state.action_limit),
            state.reason, state.resume_stage, state.frontier, state.descriptor, extra)


def _trace_v3(run: TeamworkRun, prefixes: list | None = None) -> tuple:
    """Replay actual evaluation episodes and a reserved, required finish sequence.

    With ``prefixes`` (W-02), one replay also appends, for every ``i``, what this
    function returns for ``observations[:i]``, so a caller that needs every replayed
    action reads them from one pass instead of one replay per prefix.
    """
    plan = run.retinue_plan
    if plan is None:
        raise ValueError("RETINUE_PLAN_REQUIRED")
    plan.validate_totality()
    state = _V3(run, plan)
    _require_continuation_positions(run, state.points)
    if run.intelligence and run.intelligence.coverage_gaps:
        state.stop("INTAKE_COVERAGE_OPEN", "blocked")
    for index in range(len(run.observations) + 1):
        if _v3_step(state, run, index, prefixes):
            break
    return _v3_result(state)



from .actions import (_validate_retinue_observation, _validate_retained_role_bytes, next_action, _schedule_of, _seat_id_set, _blind_review, _strip_action_state, _producer_index, _intake_build_ids, _keep_intake_build, _trim_blind_observations, _action_wire, _read_sources, _merged_artifacts, _collect_materials, _role_step, _assigned_model, _assigned_family, _role_assignment, _INTAKE_TEXT, _ROLE_TAIL, _BLIND_REVIEW_TEXT, _OPEN_REVIEW_TEXT, _HELLA_TEXT, _ABADONNA_TEXT, _MASTER_TEXT, _role_preamble, _review_suffix, _named_role_text, _role_text, _with_role, _LEARN_CONSUME, _LEARN_BINDING, _LEARN_HOST, _context_program, _learn_instructions, _latest_match, _is_bezdomny_learn, _is_host_digestion, _model_dump_or_none, _host_observation_dump, _semantic_learning_context, _LEARNING_REVIEW_TEXT, _LEARNING_CORRECTION_TEXT, _learning_phase_text, _clarification_from, _learning_bundle, _brief_operator, _visible_brief, _CLARIFICATION_PERMIT, _CLARIFICATION_CONTEXT, _with_brief, _pending_route, _with_route, _acceptance_chain, _contribution_visible, _role_contributions, _current_run_id, _candidate_text, _plan_sha, _acceptance_fields, _native_gate_batches, _HOST_CAPTURE_KEYS, _host_observation_row, _host_capture_present, _host_execution, _native_host_observations, _context_value, _assemble_action, _make_action, _require_pending_refusal, _require_tool_failure_text, _reject_illegal_alternative, _optional_tool_route, _tool_failure_metadata, tool_unavailable, _reject_legacy_observe, _require_matching_action, _stamp_assigned_field, _stamp_assignment, observe, _validate_review_digest, _route_context_changed, _validate_optional_route_context, _native_should_stop, _validate_native_receipt, _validate_native_gate_action, _ddc_prompt_digest, _ddc_premises_digest, _ddc_binding_broken, _ddc_readback_broken, _run_intake_broken, _validate_stored_intake, _validate_ddc_readback, _stopped_artifact_changed, _stopped_candidate_changed, _learn_consumption_broken, _validate_learn_consumption, _validate_host_intelligence_intake, _validate_current_contracts, _learning_paths_apply, _artifacts_rebound, _require_retained_keys, _validate_digest_bindings, _validate_retinue_artifacts, _acceptance_identity_unbound, _acceptance_check_unbound, _validate_acceptance_recheck, _path_text_changed, _paths_changed, _reason_present, _require_learning_outcome, _stamp_learning_stage, _validate_learning_outcome, _stamp_learning_review, _bound_learning_applies, _missing_learning_output, _require_bound_application, _bound_source_id, _bound_recheck_identity, _bound_recheck_unbound, _validate_bound_recheck, _digestion_ancestry_broken, _validate_bound_digest, _validate_bound_intelligence, _validate_action_result)
from .run import (TeamworkRun, _require_acceptance_binding, _require_start_plan, _reject_unbound_explicit_checks, _require_checker_command, _teamwork_schema, _teamwork_run_id, _teamwork_objective, start_teamwork, _reject_legacy_resume, _reject_open_intake, _observation_coverage_open, _reject_open_sources, _reject_unstopped_resume, _require_continuation_allowance, resume_teamwork, _automatic_density_checkpoint, _density_checkpoint, _drive_executor_gate, _executor_failure, _drive_one, drive_teamwork, ref_parallel_blind_cohort_dispatch, _cohort_schedule, _cohort_first_action, _cohort_producer_match, _cohort_producer, _cohort_trace_producer, _cohort_step_closed, _collect_blind_actions, _run_cohort, _merge_cohort_seat, _merge_cohort, parallel_blind_cohort_dispatch, apply_preset_to_run, pack_run_bundle, verify_run_bundle, replay_run_bundle)
