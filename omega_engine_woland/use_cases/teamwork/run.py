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

from pydantic import BaseModel, ConfigDict, Field, PrivateAttr, field_validator, model_serializer, model_validator

from omega_engine_woland.domain.checked_reuse import BoundReuseFile, CheckedReuseResult
from omega_engine_woland.domain.ddc_program import DdcProgramBinding
from omega_engine_woland.domain.native_gate_check import NativeGateCheck, decode_native_json, native_gate_summary, validate_native_gate_receipt
from omega_engine_woland.use_cases.teamwork_schedule import RetinueSchedule, seat_decision

from .brief import (CURRENT_TEAMWORK_VERSIONS, RETINUE_ROLE_ORDER, PRESET_CONFIGURATIONS, load_retinue_preset, FalsificationTicket, FalsificationQueue, RetinueStep, RetinuePlan, _role_ids, _seat_ids, _require_retinue_order, _retinue_stage, _operation_lookup, _validate_bound_operation, _validate_operation_binding, _validate_retinue_communication, _validate_retinue_step, _retinue_role_id, _retinue_members, _compiled_step, _compiled_steps, build_retinue_plan, TeamworkObservation, TeamworkHostObservation, TeamworkDdcProgram, IntelligenceRead, TaskCheck, HostAcceptanceRequirement, TeamworkContinuation, AttachedOperad, TeamworkBrief, OptionalToolRoute, TeamworkAction, POST_RUN_LEARNING_INSTRUCTIONS, _INSTRUCTIONS, _pop_blank_fields, _pop_named, _pop_absent_binding, _pop_historical_action_fields, _reuse_selected, _any_present, _any_missing, _reuse_binding_broken, _validate_checked_reuse, _non_string_key, _closed_artifact_schema, _validate_closed_schema, _clarification_unbound, _validate_clarification_policy, _validate_clarification_acceptance, _validate_feedback_policy_version, _validate_v2_acceptance, _validate_current_allowance, _validate_v4_workflow, _validate_retinue_workflow, _reject_legacy_native_gate, _required_role_ids, _observed_role_ids, _schedule_skips, _skipped_role_ids, _missing_role_ids, _roles_in, _APPROVAL_WORDS, _reviewer_finding_set, _host_observations, _host_finding_set, _host_check_failed, _observation_faults, _trace_fault_pair, _coverage_base, _attach_schedule_coverage, _measured_retinue_coverage, _task_identity, _open_findings, _gap_sources, _coverage_gap_names, _finish_pending, _attach_current_continuation, _continuation_record, _course, intelligence_sources, _optional_route, _f0_list, _f0_two_args, _f0_from_args, _f0_kwargs_findings, _f0_kwargs_verdict, _f0_from_kwargs, _f0_require_active, _f0_dict_faults, _f0_host_faults, _f0_text, _f0_approval, _f0_reproduced, _f0_row, _f0_split_findings, _f0_flagged, _f0_result, evaluate_f0_submission, effective_acceptance, ddc_task_premises)
from .legacy import (_indexed_points, _continuation_past_end, _require_continuation_positions, _intake_frontier, _Legacy, _legacy_cap, _legacy_resume, _legacy_block, _legacy_findings, _legacy_review_stage, _legacy_digest_stage, _legacy_learn_changed, _legacy_clear_stage, _legacy_checked, _legacy_apply, _legacy_step, _legacy_intake_block, _trace_legacy, _observation_prefix, _Retinue, _retinue_cap, _retinue_resume_reason, _retinue_resume, _retinue_bind, _retinue_block, _retinue_produced, _retinue_reviewed, _retinue_clear_recheck, _retinue_clear_learn, _retinue_clear_checked, _retinue_checked, _retinue_progress, _retinue_same_repair, _retinue_frontier_gate, _retinue_apply, _retinue_step, _retinue_result, _retinue_intake_block, _trace_retinue)
from .trace_v3 import (_trace, _query_shape, _artifact_digest_matches, _decode_query_candidate, _query_candidate, _CAPTURE_KEYS, _query_host_check, _query_check_binding, _query_capture_meta, _query_capture_shape, _capture_byte, _capture_bytes, _capture_streams_match, _query_output_head, _query_output_binding, _query_output_matches, _query_disposition_record, _checked_query_body, _checked_query_disposition, _v3_final_diagnostics, _v3_semantic_finish, _pending_plan, _pending_repair, _pending_recheck, _pending_digest, _pending_learning_review, _pending_store, _pending_learn, _pending_complete, _V3_PENDING, _v3_pending, _v3_after_learning, _v3_stopped_mode, _V3, _V3_EVAL_MODES, _V3_LEARN_MODES, _v3_eval_finish_actions, _v3_allow_eval, _v3_learn_finish_actions, _v3_learn_action_stop, _v3_learn_eval_stop, _v3_allow_learn, _v3_allowance, _v3_resume_learning, _v3_resume_point, _v3_context, _v3_bind, _v3_spend, _v3_route, _v3_take_route, _v3_blocked_destination, _v3_on_blocked, _v3_produced, _v3_after_build, _v3_corrected_mode, _v3_learning_review, _v3_check_claim_digest, _cohort_clean_findings, _v3_note_clean, _v3_same_repair, _v3_cohort_done, _v3_after_cohort_review, _v3_after_review, _claim_overlaps, _matching_claims, _v3_account_host_failed, _v3_host_failed, _v3_account_recheck, _handoff_entry, _other_residual, _collect_handoff, _v3_finish_digest, _v3_merge_advisory, _v3_keep_digest_query, _v3_apply_checked, _v3_reject_unchecked_query, _v3_apply_query, _v3_store_or_review, _v3_enter_repair, _v3_native_recheck_mode, _v3_source_recheck_mode, _v3_after_recheck_mode, _v3_after_query, _v3_after_recheck_or_digest, _v3_store_mode, _v3_after_store, _v3_clear_handoff, _v3_learn_query, _v3_learn_follow, _v3_learn_next, _v3_after_learn, _v3_native_post, _v3_native_learn_post, _v3_native_plan, _v3_native_recheck, _v3_native_learn_recheck, _v3_native_finish, _V3_NATIVE, _v3_after_native, _v3_after_complete, _V3_STAGE, _v3_apply_stage, _v3_observe, _v3_step, _v3_result, _trace_v3)
from .actions import (_validate_retinue_observation, _validate_retained_role_bytes, next_action, _schedule_of, _seat_id_set, _blind_review, _strip_action_state, _producer_index, _intake_build_ids, _keep_intake_build, _trim_blind_observations, _action_wire, _read_sources, _merged_artifacts, _collect_materials, _role_step, _assigned_model, _assigned_family, _role_assignment, _INTAKE_TEXT, _ROLE_TAIL, _BLIND_REVIEW_TEXT, _OPEN_REVIEW_TEXT, _HELLA_TEXT, _ABADONNA_TEXT, _MASTER_TEXT, _role_preamble, _review_suffix, _named_role_text, _role_text, _with_role, _LEARN_CONSUME, _LEARN_BINDING, _LEARN_HOST, _context_program, _learn_instructions, _latest_match, _is_bezdomny_learn, _is_host_digestion, _model_dump_or_none, _host_observation_dump, _semantic_learning_context, _LEARNING_REVIEW_TEXT, _LEARNING_CORRECTION_TEXT, _learning_phase_text, _clarification_from, _learning_bundle, _brief_operator, _visible_brief, _CLARIFICATION_PERMIT, _CLARIFICATION_CONTEXT, _with_brief, _pending_route, _with_route, _acceptance_chain, _contribution_visible, _role_contributions, _current_run_id, _candidate_text, _plan_sha, _acceptance_fields, _native_gate_batches, _HOST_CAPTURE_KEYS, _host_observation_row, _host_capture_present, _host_execution, _native_host_observations, _context_value, _assemble_action, _make_action, _require_pending_refusal, _require_tool_failure_text, _reject_illegal_alternative, _optional_tool_route, _tool_failure_metadata, tool_unavailable, _reject_legacy_observe, _require_matching_action, _stamp_assigned_field, _stamp_assignment, observe, _validate_review_digest, _route_context_changed, _validate_optional_route_context, _native_should_stop, _validate_native_receipt, _validate_native_gate_action, _ddc_prompt_digest, _ddc_premises_digest, _ddc_binding_broken, _ddc_readback_broken, _run_intake_broken, _validate_stored_intake, _validate_ddc_readback, _stopped_artifact_changed, _stopped_candidate_changed, _learn_consumption_broken, _validate_learn_consumption, _validate_host_intelligence_intake, _validate_current_contracts, _learning_paths_apply, _artifacts_rebound, _require_retained_keys, _validate_digest_bindings, _validate_retinue_artifacts, _acceptance_identity_unbound, _acceptance_check_unbound, _validate_acceptance_recheck, _path_text_changed, _paths_changed, _reason_present, _require_learning_outcome, _stamp_learning_stage, _validate_learning_outcome, _stamp_learning_review, _bound_learning_applies, _missing_learning_output, _require_bound_application, _bound_source_id, _bound_recheck_identity, _bound_recheck_unbound, _validate_bound_recheck, _digestion_ancestry_broken, _validate_bound_digest, _validate_bound_intelligence, _validate_action_result)

class TeamworkRun(BaseModel):
    model_config = ConfigDict(extra="forbid", frozen=True)
    _cohort_dispatch: dict[str, Any] | None = PrivateAttr(default=None)
    schema_version: Literal["omega.woland.teamwork.v1", "omega.woland.teamwork.v2", "omega.woland.teamwork.v3", "omega.woland.teamwork.v4"] = "omega.woland.teamwork.v1"
    run_id: str = Field(min_length=1)
    objective: str = Field(min_length=1)
    executor: Literal["ide", "openrouter", "anthropic"] = "ide"
    max_repairs: int = Field(default=1, ge=0, le=3, strict=True)
    max_actions: int = Field(default=32, ge=1, strict=True)
    learn_after_run: bool = Field(default=False, strict=True)
    provider_binding: dict[str, Any] | None = None
    continuations: tuple[TeamworkContinuation, ...] = ()
    observations: tuple[TeamworkObservation, ...] = ()
    pending_prompt: dict[str, Any] | None = None
    intelligence: IntelligenceRead | None = None
    checker_id: str = ""
    check_command: tuple[str, ...] = ()
    retinue_plan: RetinuePlan | None = None
    acceptance_check: HostAcceptanceRequirement | None = None
    max_evaluations: int = Field(default=10, ge=1, le=10, strict=True)
    episode_binding: dict[str, Any] | None = None
    brief: TeamworkBrief | None = None
    feedback_policy: Literal["semantic_digestion_v1", "semantic_digestion_v2"] | None = None
    native_gate_check: NativeGateCheck | None = None
    # Review of #1641 (P1): the scheduling rule a repair cohort follows is part of the
    # recorded run. None is every history written before it, replayed under the rule it
    # was recorded with (every finder reruns, nothing is carried); finding_scope_v1 reruns
    # only the seats whose finding scopes the repair touched and carries the rest open.
    repair_scope_policy: Literal["finding_scope_v1"] | None = None
    # Woland reference 2026-11-16 W-03: check_first_v1 runs the bound acceptance check
    # right after each build or repair, so a failing candidate goes to repair before any
    # review lap. None keeps the recorded order (review lap, then check); new runs opt in
    # through start_teamwork(check_order_policy=...).
    check_order_policy: Literal["check_first_v1"] | None = None
    # W-01: retry_invalid_reply_v1 treats a schema- or finding-invalid model reply like a
    # transport failure and asks the same seat again, up to the four PFP attempts, instead
    # of stopping the run. None replays every earlier history, where such a reply stopped it.
    reply_retry_policy: Literal["retry_invalid_reply_v1"] | None = None

    @property
    def cohort_dispatch(self) -> dict[str, Any] | None:
        return self._cohort_dispatch

    @model_serializer(mode="wrap")
    def versioned_wire(self, handler):
        result = handler(self)
        for key in ("pending_prompt", "brief", "feedback_policy", "repair_scope_policy",
                    "check_order_policy", "reply_retry_policy"):
            if getattr(self, key) is None:
                result.pop(key, None)
        if self.schema_version != "omega.woland.teamwork.v4":
            result.pop("native_gate_check", None)
        if self.schema_version not in CURRENT_TEAMWORK_VERSIONS:
            result.pop("max_evaluations", None)
            result.pop("episode_binding", None)
            if result.get("acceptance_check"):
                result["acceptance_check"].pop("check_source_paths", None)
        return result

    @model_validator(mode="after")
    def validate_workflow(self):
        _validate_clarification_acceptance(self)
        _validate_feedback_policy_version(self)
        if self.repair_scope_policy and self.schema_version not in CURRENT_TEAMWORK_VERSIONS:
            raise ValueError("REPAIR_SCOPE_POLICY_WORKFLOW_MISMATCH: historical workflows keep their rule")
        if ((self.check_order_policy or self.reply_retry_policy)
                and self.schema_version not in CURRENT_TEAMWORK_VERSIONS):
            raise ValueError("STEP_POLICY_WORKFLOW_MISMATCH: historical workflows keep their rule")
        if self.schema_version in ("omega.woland.teamwork.v2", *CURRENT_TEAMWORK_VERSIONS):
            _validate_retinue_workflow(self)
        elif self.retinue_plan is not None or self.acceptance_check is not None:
            raise ValueError("LEGACY_RETINUE_BACKDATE_FORBIDDEN")
        _reject_legacy_native_gate(self)
        return self

    @property
    def work_status(self) -> str:
        stage, _producer = _course(self)
        if self.schema_version in CURRENT_TEAMWORK_VERSIONS:
            stopped = _trace_v3(self)[8]["stopped_status"]
            if stopped:
                return stopped
        return "pending_host" if stage in _INSTRUCTIONS else stage

    @property
    def evidence_verdict(self) -> str:
        return self.verdict_record["verdict"]

    @property
    def verdict_record(self) -> dict[str, Any]:
        """The host check alone decides; see ``verdict.checker_verdict``."""
        from .verdict import checker_verdict

        _stage, producer = _course(self)
        return checker_verdict(self, producer)

    @property
    def native_gate_coverage(self) -> dict[str, Any]:
        if self.schema_version != "omega.woland.teamwork.v4":
            return {"status": "LEGACY_UNMEASURED", "authority_effect": "None"}
        _trace(self)
        receipt = next((item.metadata.get("native_gate_receipt") for item in reversed(self.observations)
                        if item.metadata.get("native_gate_receipt")), None)
        return native_gate_summary(receipt)

    @property
    def native_gate_residuals(self) -> dict[str, Any]:
        """Unmeasured apart from failed, and the retained missing inputs per gate.

        The counts come from the native census of ``native_gate_coverage``; the
        input report is the one retained on the latest native observation, read
        back unchanged. AuthorityEffect: None.
        """
        coverage = self.native_gate_coverage
        if coverage.get("status") == "LEGACY_UNMEASURED":
            return {"status": "LEGACY_UNMEASURED", "authority_effect": "None"}
        from omega_engine_woland.domain.native_gate_check import native_gate_residual_census

        inputs = next((item.metadata.get("native_gate_inputs") for item in reversed(self.observations)
                       if item.metadata.get("native_gate_receipt")), None)
        return {"census": native_gate_residual_census(coverage),
                "missing_inputs": _missing_input_rows(inputs), "authority_effect": "None"}

    @property
    def retinue_coverage(self) -> dict[str, Any]:
        """Observed role contributions, never independent-agent or correctness claims."""
        if self.retinue_plan is None:
            return {"status": "LEGACY_UNMEASURED", "required": [], "observed": [], "missing": [], "complete": False}
        return _measured_retinue_coverage(self)

    @property
    def continuation_status(self) -> dict[str, Any]:
        trace = _trace(self)
        stage, _producer, spent, limits, reason, pending, findings = trace[:7]
        return _continuation_record(self, trace, stage, spent, limits, reason, pending, findings)

def _missing_input_rows(inputs) -> list[dict[str, Any]] | None:
    """Rows of a retained input report that name absent witnesses, unchanged."""
    if not isinstance(inputs, dict):
        return None
    return [{"gate_id": row["gate_id"], "status": row["status"], "refusal_code": row["refusal_code"],
             "missing_inputs": row["missing_inputs"], "reason": row["reason"]}
            for row in inputs.get("rows", ()) if row.get("missing_inputs")]


def _require_acceptance_binding(acceptance_check, intelligence, checker_id, check_command) -> None:
    if acceptance_check is None and not (intelligence and checker_id.strip() and check_command):
        raise ValueError("ACCEPTANCE_BINDING_REQUIRED: select the original independent host check before work")

def _require_start_plan(retinue_plan) -> None:
    if retinue_plan is None:
        raise ValueError("RETINUE_PLAN_REQUIRED: bind the governed 22-member plan at composition")

def _reject_unbound_explicit_checks(checker_id, check_command, intelligence, acceptance_check) -> None:
    if (checker_id or check_command) and intelligence is None and acceptance_check is None:
        raise ValueError("ACCEPTANCE_BINDING_REQUIRED: explicit checks need source-bound acceptance")

def _require_checker_command(intelligence, checker_id, check_command) -> None:
    if intelligence and (not checker_id.strip() or not check_command):
        raise ValueError("CHECKER_REQUIRED: bind the original acceptance command at intake")

def _teamwork_schema(native_gate_check) -> str:
    return "omega.woland.teamwork.v4" if native_gate_check is not None else "omega.woland.teamwork.v3"

def _teamwork_run_id(run_id: str | None) -> str:
    return run_id if run_id else uuid.uuid4().hex

def _teamwork_objective(objective: str, brief) -> str:
    return objective if (brief and brief.density_dimension is not None) else objective.strip()

def start_teamwork(
    objective: str, *, executor: Literal["ide", "openrouter", "anthropic"] = "ide",
    max_repairs: int = 1, run_id: str | None = None, intelligence: IntelligenceRead | None = None,
    checker_id: str = "", check_command: tuple[str, ...] = (), max_actions: int | None = None,
    learn_after_run: bool = True, retinue_plan: RetinuePlan | None = None,
    acceptance_check: HostAcceptanceRequirement | None = None, max_evaluations: int = 10,
    brief: TeamworkBrief | None = None, native_gate_check: NativeGateCheck | None = None,
    check_order_policy: Literal["check_first_v1"] | None = None,
) -> TeamworkRun:
    _require_acceptance_binding(acceptance_check, intelligence, checker_id, check_command)
    _require_start_plan(retinue_plan)
    _reject_unbound_explicit_checks(checker_id, check_command, intelligence, acceptance_check)
    _require_checker_command(intelligence, checker_id, check_command)
    schema = _teamwork_schema(native_gate_check)
    return TeamworkRun(
        schema_version=schema, native_gate_check=native_gate_check,
        retinue_plan=retinue_plan, acceptance_check=acceptance_check, run_id=_teamwork_run_id(run_id),
        objective=_teamwork_objective(objective, brief), executor=executor, max_repairs=max_repairs,
        intelligence=intelligence, checker_id=checker_id, check_command=check_command,
        max_actions=_default_action_cap(max_actions, max_repairs, schema),
        learn_after_run=learn_after_run, max_evaluations=max_evaluations,
        brief=brief, feedback_policy="semantic_digestion_v2", repair_scope_policy="finding_scope_v1",
        reply_retry_policy="retry_invalid_reply_v1",
        # W-03 is opt-in for now: older walk-through tests still encode review-then-check.
        check_order_policy=check_order_policy,
    )

def _default_action_cap(max_actions: int | None, max_repairs: int, schema: str) -> int:
    """An explicit cap wins; v4 is sized from its plan; v3 keeps its recorded 48.

    Historical v3 action ids hash the cap, so its default cannot move (F4; second
    review of #1628: the direct entry and the factory now agree).
    """
    if max_actions is not None:
        return max_actions
    if schema != "omega.woland.teamwork.v4":
        return 48
    from .allowance import planned_action_allowance

    return planned_action_allowance(max_repairs=max_repairs, workflow_version=schema)

def _reject_legacy_resume(run: TeamworkRun) -> None:
    if run.schema_version not in CURRENT_TEAMWORK_VERSIONS:
        raise ValueError("LEGACY_WORKFLOW_READ_ONLY: start a new governed run and retain this history")
    if run.feedback_policy is None:
        raise ValueError("LEGACY_FEEDBACK_READ_ONLY: retain historical feedback semantics")

def _reject_open_intake(run: TeamworkRun) -> None:
    if run.intelligence and run.intelligence.coverage_gaps:
        raise ValueError("INTAKE_COVERAGE_OPEN: repaired source requires explicit new intake")

def _observation_coverage_open(result: TeamworkObservation) -> bool:
    return bool(result.intelligence and result.intelligence.coverage_gaps)

def _reject_open_sources(run: TeamworkRun) -> None:
    for result in run.observations:
        if _observation_coverage_open(result):
            raise ValueError("SOURCE_COVERAGE_OPEN: preserve the unreadable descendant; resumption cannot erase its gaps")

def _reject_unstopped_resume(run: TeamworkRun) -> None:
    if run.work_status not in ("blocked", "partial"):
        raise ValueError("RUN_NOT_STOPPED: continue the pending action or retain completed work")
    if next_action(run) is not None:
        raise ValueError("FINISH_REQUIRED: retain DDC and Bezdomny before resuming stopped work")

def _require_continuation_allowance(continued: TeamworkRun) -> None:
    continued_trace = _trace_v3(continued)
    if continued_trace[8]["stopped_status"]:
        raise ValueError("CONTINUATION_ALLOWANCE_REQUIRED: " + continued_trace[4])
    if next_action(continued) is None:
        raise ValueError("CONTINUATION_ALLOWANCE_REQUIRED: grant only the explicit additional work needed")

def resume_teamwork(
    run: TeamworkRun, *, parent_state_path: str, parent_state_sha256: str, reason: str,
    additional_repairs: int = 0, additional_actions: int = 0,
    acceptance_successor: HostAcceptanceRequirement | None = None,
) -> TeamworkRun:
    """Retry stopped work with retained history and only explicit additive grants."""
    _reject_legacy_resume(run)
    _reject_open_intake(run)
    _reject_open_sources(run)
    _reject_unstopped_resume(run)
    point = TeamworkContinuation(after_observations=len(run.observations), reason=reason.strip(),
        parent_state_path=parent_state_path, parent_state_sha256=parent_state_sha256,
        additional_repairs=additional_repairs, additional_actions=additional_actions,
        acceptance_successor=acceptance_successor)
    continued = run.model_copy(update={"continuations": (*run.continuations, point)})
    effective_acceptance(continued)
    _require_continuation_allowance(continued)
    return continued

def _automatic_density_checkpoint(checkpoint, run: TeamworkRun):
    return checkpoint is None and run.brief and run.brief.density_dimension is not None

def _density_checkpoint(run: TeamworkRun):
    from ...infrastructure.teamwork_state import default_state_path, save_teamwork_state
    state_path = default_state_path(run)
    def checkpoint(updated):
        report = save_teamwork_state(state_path, updated)
        if report["status"] == "REPORTING_FAILED":
            import warnings
            warnings.warn("Woland reporting failed; state retained: " + report["detail"], RuntimeWarning)
    return checkpoint

def _drive_executor_gate(run: TeamworkRun, executor) -> None:
    if run.schema_version not in CURRENT_TEAMWORK_VERSIONS:
        raise ValueError("LEGACY_WORKFLOW_READ_ONLY: historical states cannot dispatch workers")
    if run.feedback_policy is None:
        raise ValueError("LEGACY_FEEDBACK_READ_ONLY: historical states cannot dispatch workers")
    if getattr(executor, "execution_mode", "ide") != run.executor:
        raise ValueError("EXECUTOR_MISMATCH: bound executor differs from the selected run mode")

def _executor_failure(run: TeamworkRun, action: TeamworkAction, exc: Exception) -> TeamworkObservation:
    return TeamworkObservation(
        action_id=action.action_id, worker=f"bound {run.executor} executor", blocked=True,
        summary=f"EXECUTOR_FAILED: {type(exc).__name__}",
        metadata={"role_id": action.role_id, "failure_code": "EXECUTOR_FAILED", "error_message": str(exc)[:500]},
    )

def _drive_one(run: TeamworkRun, executor, action: TeamworkAction, checkpoint) -> TeamworkRun:
    try:
        result = executor(action)
    except Exception as exc:
        result = _executor_failure(run, action, exc)
    run = observe(run, result)
    if checkpoint is not None:
        checkpoint(run)
    return run

def drive_teamwork(
    run: TeamworkRun, executor: Callable[[TeamworkAction], TeamworkObservation] | None = None,
    *, checkpoint: Callable[[TeamworkRun], None] | None = None,
) -> TeamworkRun:
    """Run a bound callback, or leave a genuinely unbound IDE action pending."""
    automatic_checkpoint = _automatic_density_checkpoint(checkpoint, run)
    if automatic_checkpoint:
        checkpoint = _density_checkpoint(run)
    if executor is None:
        if automatic_checkpoint:
            checkpoint(run)
        return run
    _drive_executor_gate(run, executor)
    if automatic_checkpoint:
        checkpoint(run)
    while (action := next_action(run)) is not None:
        run = _drive_one(run, executor, action, checkpoint)
    return run

def ref_parallel_blind_cohort_dispatch(
    pre_cohort_state: dict[str, Any], cohort_roles: list[str],
    reviewer_functions: dict[str, Callable[[dict[str, Any]], list[str]]], closed_roster: tuple[str, ...],
) -> tuple[dict[str, Any], list[dict[str, Any]]]:
    """Execute parallel blind cohort dispatch against reference dictionary state."""
    raw_results: dict[str, list[str]] = {}
    raw_errors: dict[str, Exception] = {}
    for role in cohort_roles:
        fn = reviewer_functions.get(role, lambda state: [])
        try:
            raw_results[role] = fn(dict(pre_cohort_state))
        except Exception as exc:
            raw_errors[role] = exc
    state_bytes = json.dumps(pre_cohort_state, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")
    state_digest = hashlib.sha256(state_bytes).hexdigest()
    ordered_observations: list[dict[str, Any]] = []
    for role in closed_roster:
        if role in raw_results:
            ordered_observations.append({"role_id": role, "view": "blind", "findings": raw_results[role], "bound_state_digest": state_digest})
        elif role in raw_errors:
            exc = raw_errors[role]
            ordered_observations.append({
                "role_id": role, "view": "blind", "findings": [], "blocked": True,
                "failure_code": "EXECUTOR_FAILED", "error_type": type(exc).__name__,
                "error_message": str(exc)[:500], "bound_state_digest": state_digest,
            })
    combined_findings = [f for obs in ordered_observations for f in obs["findings"]]
    return {**pre_cohort_state, "cohort_findings": combined_findings,
            "cohort_clean": not combined_findings and not raw_errors}, ordered_observations

def _cohort_schedule(run: TeamworkRun):
    return None if (run.retinue_plan is None or run.retinue_plan.schedule is None) else run.retinue_plan.schedule

def _cohort_first_action(run: TeamworkRun):
    action = next_action(run)
    return None if (action is None or action.kind != "review") else action

def _cohort_producer_match(obs: TeamworkObservation, candidate: str) -> bool:
    if obs.content != candidate:
        return False
    return True if obs.content else obs.metadata.get("role_id") in {"jeremy", "margarita"}

def _cohort_producer(run: TeamworkRun, candidate: str):
    for obs in reversed(run.observations):
        if _cohort_producer_match(obs, candidate):
            return obs
    return None

def _cohort_trace_producer(run: TeamworkRun):
    return (_trace_v3(run) if run.schema_version in CURRENT_TEAMWORK_VERSIONS else _trace_retinue(run))[1]

def _cohort_step_closed(step, schedule) -> bool:
    return step.phase != "review" or schedule.policy(step.role_id).view != "blind"

def _cohort_decision_context(run: TeamworkRun) -> tuple[int, bool, bool, frozenset[str]]:
    if run.retinue_plan is None or run.schema_version not in CURRENT_TEAMWORK_VERSIONS:
        return 0, False, False, frozenset()
    state = _V3(run, run.retinue_plan)
    for idx in range(len(run.observations) + 1):
        if _v3_step(state, run, idx):
            break
    return state.clean_streak, bool(state.frontier), state.in_repair_cohort, state.prior_finders

def _collect_blind_actions(run: TeamworkRun, schedule, first_action, producer) -> list:
    actions, collecting = [], False
    streak, has_findings, repair_cohort, prior_finders = _cohort_decision_context(run)
    for step in run.retinue_plan.steps:
        if step.role_id == first_action.role_id:
            collecting = True
        if collecting and _cohort_step_closed(step, schedule):
            break
        if collecting:
            policy = schedule.policy(step.role_id)
            eff_streak = 0 if (policy.activation == "until_quorum" and streak < schedule.quorum_clean_reviews) else streak
            why = seat_decision(schedule, step.role_id, clean_streak=eff_streak,
                cohort_has_findings=has_findings, repair_cohort=repair_cohort, prior_finders=prior_finders)
            if why is None:
                actions.append(_make_action(run, "review", producer, (), (step.role_id, step.phase, step.communication)))
    return actions

def _run_cohort(futures, actions, executor, max_workers, run: TeamworkRun | None = None) -> dict:
    results = {}
    with futures.ThreadPoolExecutor(max_workers=max_workers or len(actions)) as pool:
        future_map = {pool.submit(executor, act): act for act in actions}
        for future in futures.as_completed(future_map):
            act = future_map[future]
            try:
                results[act.role_id] = future.result()
            except Exception as exc:
                if run is None:
                    raise
                results[act.role_id] = _executor_failure(run, act, exc)
    return results

def _merge_cohort_seat(run: TeamworkRun, results: dict, role_id: str, excluded_roles=(), executor=None):
    pending = next_action(run)
    if pending is None or pending.kind != "review":
        return run, True
    if pending.role_id != role_id:
        return run, False
    if role_id not in results:
        if executor is None or role_id not in excluded_roles:
            return run, False
        try:
            results[role_id] = executor(pending)
        except Exception as exc:
            results[role_id] = _executor_failure(run, pending, exc)
    return observe(run, results[role_id]), False

def _merge_cohort(run: TeamworkRun, results: dict, excluded_roles: list[str] | None = None, executor=None) -> TeamworkRun:
    retained: list[str] = []
    window_excl = set(excluded_roles or ())
    for role_id in RETINUE_ROLE_ORDER:
        prev_len = len(run.observations)
        run, _stop = _merge_cohort_seat(run, results, role_id, excluded_roles=window_excl, executor=executor)
        if len(run.observations) > prev_len:
            retained.append(role_id)
    dispatched = [r for r in RETINUE_ROLE_ORDER if r in results]
    ordered_obs = tuple(results[r] for r in dispatched)
    speculative = [r for r in dispatched if r not in retained]
    skipped_sched = [s["role_id"] for s in run.retinue_coverage.get("schedule_skips", [])]
    excl = (set(excluded_roles or ()) - set(retained)) | set(skipped_sched) | set(speculative)
    all_skipped = [r for r in RETINUE_ROLE_ORDER if r in excl]
    run._cohort_dispatch = {
        "dispatched_roles": dispatched, "retained_roles": retained,
        "succeeded_roles": [r for r in dispatched if not results[r].blocked],
        "failed_roles": [r for r in dispatched if results[r].blocked],
        "speculative_roles": speculative, "skipped_roles": all_skipped,
        "charged_calls": len(dispatched), "retained_calls": len(retained),
        "speculative_calls": len(speculative), "observations": ordered_obs,
    }
    return run

def parallel_blind_cohort_dispatch(
    run: TeamworkRun, executor: Callable[[TeamworkAction], TeamworkObservation], *, max_workers: int | None = None,
) -> TeamworkRun:
    """Dispatch a cohort of blind reviewers concurrently and observe in deterministic roster order."""
    import concurrent.futures

    _drive_executor_gate(run, executor)
    schedule = _cohort_schedule(run)
    if schedule is None:
        return run
    first_action = _cohort_first_action(run)
    if first_action is None or schedule.policy(first_action.role_id).view != "blind":
        return run
    producer = _cohort_producer(run, first_action.candidate) or _cohort_trace_producer(run)
    actions = _collect_blind_actions(run, schedule, first_action, producer)
    if not actions:
        return run
    dispatched_set = {a.role_id for a in actions}
    cohort_window: list[str] = []
    in_window = False
    for step in run.retinue_plan.steps:
        if step.role_id == first_action.role_id:
            in_window = True
        if in_window and _cohort_step_closed(step, schedule):
            break
        if in_window and step.role_id not in dispatched_set:
            cohort_window.append(step.role_id)
    results = _run_cohort(concurrent.futures, actions, executor, max_workers, run=run)
    return _merge_cohort(run, results, excluded_roles=cohort_window, executor=executor)

def apply_preset_to_run(run: TeamworkRun, preset_name: str) -> TeamworkRun:
    """Attach preset to retinue plan and validate tier mappings."""
    if run.retinue_plan is None:
        return run
    load_retinue_preset(preset_name)
    return run.model_copy(update={"retinue_plan": run.retinue_plan.model_copy(update={"preset": preset_name})})

BUNDLE_DIGEST_SCOPE = "preset+prompt_family_versions+checker_ids"
PAYLOAD_DIGEST_SCOPE = (
    "schema_version+bundle_digest+bundle_digest_scope+payload_digest_scope+run_id+objective+"
    "initial_state_digest+final_state_digest+retinue_coverage+turns+partial_replay_allowed"
)
_PAYLOAD_KEYS = ("schema_version", "bundle_digest", "bundle_digest_scope", "payload_digest_scope", "run_id", "objective",
                 "initial_state_digest", "final_state_digest", "retinue_coverage", "turns", "partial_replay_allowed")

def _canonical_json_sha256(payload: Any) -> str:
    raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("utf-8")
    return hashlib.sha256(raw).hexdigest()

def _run_state_digest(run: TeamworkRun) -> str:
    return _canonical_json_sha256(run.model_dump(mode="json"))

def _run_initial_digest(run: TeamworkRun) -> str:
    return _run_state_digest(run.model_copy(update={"observations": (), "continuations": (), "pending_prompt": None}))

def _compute_payload_digest(bundle_data: dict[str, Any]) -> str:
    return _canonical_json_sha256({k: bundle_data[k] for k in _PAYLOAD_KEYS})

def pack_run_bundle(
    run: TeamworkRun, preset_name: str, prompt_family_versions: dict[str, str],
    checker_ids: list[str], turns: list[dict[str, Any]] | None = None, *, allow_partial: bool | None = None,
) -> dict[str, Any]:
    from omega_engine_woland.use_cases.yardstick import compute_bundle_digest

    if allow_partial is not None and type(allow_partial) is not bool:
        raise ValueError("INVALID_ALLOW_PARTIAL: allow_partial must be a bool or None")
    b_digest = compute_bundle_digest(preset_name, prompt_family_versions, checker_ids)
    partial = (next_action(run) is not None) if allow_partial is None else allow_partial
    bundle: dict[str, Any] = {
        "schema_version": "omega.woland.run-bundle.v1", "bundle_digest": b_digest,
        "bundle_digest_scope": BUNDLE_DIGEST_SCOPE, "payload_digest_scope": PAYLOAD_DIGEST_SCOPE,
        "preset": preset_name, "prompt_family_versions": dict(prompt_family_versions),
        "checker_ids": sorted(checker_ids), "run_id": run.run_id, "objective": run.objective,
        "initial_state_digest": _run_initial_digest(run), "final_state_digest": _run_state_digest(run),
        "retinue_coverage": run.retinue_coverage, "turns": list(turns or []), "partial_replay_allowed": partial,
    }
    bundle["payload_digest"] = _compute_payload_digest(bundle)
    return bundle

def inspect_run_bundle(bundle_data: dict[str, Any]) -> dict[str, Any]:
    from omega_engine_woland.use_cases.yardstick import compute_bundle_digest

    if not isinstance(bundle_data, dict):
        return {"status": "INVALID_BUNDLE", "custody_status": "INVALID", "verified": False}
    try:
        expected_cfg = compute_bundle_digest(bundle_data["preset"], bundle_data["prompt_family_versions"], bundle_data["checker_ids"])
    except Exception:
        return {"status": "CONFIG_DIGEST_MISMATCH", "custody_status": "INVALID", "verified": False}
    if bundle_data.get("bundle_digest") != expected_cfg:
        return {"status": "CONFIG_DIGEST_MISMATCH", "custody_status": "INVALID", "verified": False}
    if "payload_digest" not in bundle_data:
        return {"status": "UNBOUND_LEGACY_PAYLOAD", "custody_status": "UNBOUND", "verified": False,
                "bundle_digest_scope": BUNDLE_DIGEST_SCOPE, "bundle": bundle_data}
    if (any(k not in bundle_data for k in _PAYLOAD_KEYS)
            or bundle_data.get("schema_version") != "omega.woland.run-bundle.v1"
            or bundle_data.get("bundle_digest_scope") != BUNDLE_DIGEST_SCOPE
            or bundle_data.get("payload_digest_scope") != PAYLOAD_DIGEST_SCOPE
            or type(bundle_data.get("partial_replay_allowed")) is not bool
            or not isinstance(bundle_data.get("turns"), list)):
        return {"status": "PAYLOAD_DIGEST_MISMATCH", "custody_status": "INVALID", "verified": False}
    if bundle_data.get("payload_digest") != _compute_payload_digest(bundle_data):
        return {"status": "PAYLOAD_DIGEST_MISMATCH", "custody_status": "INVALID", "verified": False}
    return {"status": "VERIFIED", "custody_status": "BOUND", "verified": True,
            "bundle_digest_scope": BUNDLE_DIGEST_SCOPE, "bundle": bundle_data}

read_run_bundle = inspect_run_bundle

def verify_run_bundle(bundle_data: dict[str, Any]) -> bool:
    return inspect_run_bundle(bundle_data).get("verified") is True

def replay_run_bundle(
    bundle_data: dict[str, Any], *, initial_run: TeamworkRun | None = None, allow_partial: bool | None = None,
) -> TeamworkRun:
    """Replay recorded turns deterministically offline with zero external provider calls."""
    if allow_partial is not None and type(allow_partial) is not bool:
        raise ValueError("INVALID_ALLOW_PARTIAL: allow_partial must be a bool or None")
    inspection = inspect_run_bundle(bundle_data)
    if not inspection.get("verified"):
        raise ValueError(f"BUNDLE_DIGEST_MISMATCH: run bundle failed integrity verification ({inspection.get('status')})")
    if initial_run is None:
        raise ValueError("INITIAL_RUN_REQUIRED: provide initial run for replay")
    if not isinstance(initial_run, TeamworkRun):
        raise ValueError("INITIAL_RUN_INVALID: initial_run must be a TeamworkRun instance")
    if initial_run.observations or initial_run.continuations or initial_run.pending_prompt is not None:
        raise ValueError("INITIAL_RUN_MISMATCH: initial_run must start with empty observations")
    if (initial_run.run_id != bundle_data["run_id"] or initial_run.objective != bundle_data["objective"]
            or _run_state_digest(initial_run) != bundle_data["initial_state_digest"]):
        raise ValueError("INITIAL_RUN_MISMATCH: initial_run does not match bundle initial_state_digest")
    run = initial_run
    for turn in bundle_data["turns"]:
        action = next_action(run)
        if action is None:
            raise ValueError("RUN_TERMINATED_EARLY: run terminated before all bundle turns replayed")
        if action.action_id != turn.get("action_id") or ("role_id" in turn and action.role_id != turn["role_id"]):
            raise ValueError(f"REPLAY_ACTION_MISMATCH: expected {turn.get('action_id')}, got {action.action_id}")
        run = observe(run, TeamworkObservation.model_validate(turn["observation"]))
    if _run_state_digest(run) != bundle_data["final_state_digest"] or run.retinue_coverage != bundle_data["retinue_coverage"]:
        raise ValueError("FINAL_STATE_MISMATCH: replayed run does not match bundle final state")
    effective_partial = bundle_data["partial_replay_allowed"] if allow_partial is None else allow_partial
    if not effective_partial and next_action(run) is not None:
        raise ValueError("PARTIAL_REPLAY_FORBIDDEN: replayed run is incomplete and partial replay is disallowed")
    return run

