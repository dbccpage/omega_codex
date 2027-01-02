"""Tests for Brief 5: Teamwork run-bundle custody and concurrent cohorts (WOL-03, WOL-04, WOL-05).

AuthorityEffect: None.
"""

from __future__ import annotations

import copy
import threading
import time
from typing import Any

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import (
    load_retinue_plan,
    load_retinue_schedule,
)
from omega_engine_woland.tests.teamwork_support import fixture_acceptance
from omega_engine_woland.tests.test_teamwork import reply
from omega_engine_woland.use_cases.teamwork.run import (
    BUNDLE_DIGEST_SCOPE,
    PAYLOAD_DIGEST_SCOPE,
    RETINUE_ROLE_ORDER,
    RetinuePlan,
    TeamworkAction,
    TeamworkObservation,
    TeamworkRun,
    apply_preset_to_run,
    inspect_run_bundle,
    next_action,
    observe,
    pack_run_bundle,
    parallel_blind_cohort_dispatch,
    read_run_bundle,
    ref_parallel_blind_cohort_dispatch,
    replay_run_bundle,
    start_teamwork,
    verify_run_bundle,
)
from omega_engine_woland.use_cases.teamwork_schedule import compile_schedule
from omega_engine_woland.use_cases.yardstick import compute_bundle_digest


def _build_initial_and_recorded_bundle(steps: int = 3) -> tuple[TeamworkRun, TeamworkRun, dict[str, Any]]:
    plan = load_retinue_plan()
    initial = start_teamwork(
        "Task for custody bundle test",
        run_id="custody_bundle_run",
        retinue_plan=plan,
        acceptance_check=fixture_acceptance(),
    )
    initial = apply_preset_to_run(initial, "cross-family")
    run = initial
    recorded_turns: list[dict[str, Any]] = []
    for _ in range(steps):
        act = next_action(run)
        if act is None:
            break
        obs = reply(act, content="def solve(): return 1" if act.kind == "build" else "")
        recorded_turns.append({
            "action_id": act.action_id,
            "role_id": act.role_id,
            "action": act.model_dump(mode="json"),
            "observation": obs.model_dump(mode="json"),
        })
        run = observe(run, obs)

    bundle = pack_run_bundle(
        run=run,
        preset_name="cross-family",
        prompt_family_versions={"begemot": "1.0", "koroviev": "1.0"},
        checker_ids=["fixture_checker"],
        turns=recorded_turns,
    )
    return initial, run, bundle


def _drive_to_first_blind_seat(plan: RetinuePlan, run_id: str, *, koroviev_findings: tuple[str, ...] = ()) -> TeamworkRun:
    run = start_teamwork(
        "Build candidate and run blind reviews",
        run_id=run_id,
        max_actions=64,
        retinue_plan=plan,
        acceptance_check=fixture_acceptance(),
    )
    while True:
        act = next_action(run)
        if act is None:
            break
        policy = plan.schedule.policy(act.role_id)
        if act.kind == "review" and policy.view == "blind":
            break
        findings = koroviev_findings if act.role_id == "koroviev" and act.phase == "review" else ()
        obs = reply(act, content="def cand(): return 42" if act.kind == "build" else "", findings=findings)
        run = observe(run, obs)
    return run


# ---------------------------------------------------------------------------
# WOL-03: Run-bundle payload binding, legacy unbound read, and initial state custody
# ---------------------------------------------------------------------------


def test_run_bundle_declares_configuration_and_payload_digest_scopes():
    initial, _run, bundle = _build_initial_and_recorded_bundle(steps=3)
    assert bundle["bundle_digest_scope"] == BUNDLE_DIGEST_SCOPE
    assert bundle["payload_digest_scope"] == PAYLOAD_DIGEST_SCOPE
    assert len(bundle["bundle_digest"]) == 64
    assert len(bundle["payload_digest"]) == 64
    assert bundle["bundle_digest"] != bundle["payload_digest"]
    assert bundle["partial_replay_allowed"] is True
    assert verify_run_bundle(bundle) is True

    inspection = inspect_run_bundle(bundle)
    assert inspection["status"] == "VERIFIED"
    assert inspection["custody_status"] == "BOUND"
    assert inspection["verified"] is True

    replayed = replay_run_bundle(bundle, initial_run=initial)
    assert len(replayed.observations) == 3


@pytest.mark.parametrize(
    "field,mutator",
    [
        ("schema_version", lambda _b: "omega.woland.run-bundle.v0"),
        ("bundle_digest", lambda _b: "0" * 64),
        ("bundle_digest_scope", lambda _b: "preset_only"),
        ("payload_digest_scope", lambda _b: "turns_only"),
        ("preset", lambda _b: "all-anthropic"),
        ("prompt_family_versions", lambda _b: {"begemot": "9.9"}),
        ("checker_ids", lambda _b: ["other_checker"]),
        ("run_id", lambda _b: "mutated_run_id"),
        ("objective", lambda _b: "Mutated objective text"),
        ("initial_state_digest", lambda _b: "a" * 64),
        ("final_state_digest", lambda _b: "b" * 64),
        ("retinue_coverage", lambda b: {**b["retinue_coverage"], "complete": True}),
        ("turns", lambda b: b["turns"][:-1]),
        ("partial_replay_allowed", lambda b: not b["partial_replay_allowed"]),
        ("payload_digest", lambda _b: "c" * 64),
    ],
)
def test_each_bundle_field_mutated_alone_fails_verification_and_replay(field: str, mutator):
    initial, _run, bundle = _build_initial_and_recorded_bundle(steps=3)
    mutated = copy.deepcopy(bundle)
    mutated[field] = mutator(mutated)

    assert verify_run_bundle(mutated) is False, f"Mutating {field} alone must fail verify_run_bundle"
    with pytest.raises(ValueError, match="BUNDLE_DIGEST_MISMATCH"):
        replay_run_bundle(mutated, initial_run=initial)


def test_turn_order_and_observation_content_mutations_fail_verification():
    initial, _run, bundle = _build_initial_and_recorded_bundle(steps=3)

    reordered = copy.deepcopy(bundle)
    reordered["turns"] = list(reversed(reordered["turns"]))
    assert verify_run_bundle(reordered) is False

    tampered_turn = copy.deepcopy(bundle)
    tampered_turn["turns"][0]["observation"]["summary"] = "tampered summary"
    assert verify_run_bundle(tampered_turn) is False
    with pytest.raises(ValueError, match="BUNDLE_DIGEST_MISMATCH"):
        replay_run_bundle(tampered_turn, initial_run=initial)


def test_legacy_bundle_without_payload_digest_reads_as_unbound_and_never_verifies():
    legacy_bundle = {
        "schema_version": "omega.woland.run-bundle.v1",
        "bundle_digest": compute_bundle_digest("cross-family", {}, []),
        "preset": "cross-family",
        "prompt_family_versions": {},
        "checker_ids": [],
        "run_id": "A",
        "objective": "A",
        "retinue_coverage": {"complete": False},
        "turns": [],
    }
    info = read_run_bundle(legacy_bundle)
    assert info["status"] == "UNBOUND_LEGACY_PAYLOAD"
    assert info["custody_status"] == "UNBOUND"
    assert info["verified"] is False
    assert info["bundle"]["run_id"] == "A"

    assert verify_run_bundle(legacy_bundle) is False
    initial, _run, _bundle = _build_initial_and_recorded_bundle(steps=0)
    with pytest.raises(ValueError, match="BUNDLE_DIGEST_MISMATCH"):
        replay_run_bundle(legacy_bundle, initial_run=initial)


def test_replay_refuses_mismatched_or_sentinel_initial_run_including_zero_turns():
    initial, _run, zero_turn_bundle = _build_initial_and_recorded_bundle(steps=0)
    assert verify_run_bundle(zero_turn_bundle) is True

    sentinel = object()
    with pytest.raises(ValueError, match="INITIAL_RUN_INVALID"):
        replay_run_bundle(zero_turn_bundle, initial_run=sentinel)  # type: ignore[arg-type]

    wrong_id_run = start_teamwork(
        "Task for custody bundle test",
        run_id="different_run_id",
        retinue_plan=load_retinue_plan(),
        acceptance_check=fixture_acceptance(),
    )
    wrong_id_run = apply_preset_to_run(wrong_id_run, "cross-family")
    with pytest.raises(ValueError, match="INITIAL_RUN_MISMATCH"):
        replay_run_bundle(zero_turn_bundle, initial_run=wrong_id_run)

    wrong_obj_run = start_teamwork(
        "Different objective",
        run_id="custody_bundle_run",
        retinue_plan=load_retinue_plan(),
        acceptance_check=fixture_acceptance(),
    )
    wrong_obj_run = apply_preset_to_run(wrong_obj_run, "cross-family")
    with pytest.raises(ValueError, match="INITIAL_RUN_MISMATCH"):
        replay_run_bundle(zero_turn_bundle, initial_run=wrong_obj_run)

    wrong_preset_run = start_teamwork(
        "Task for custody bundle test",
        run_id="custody_bundle_run",
        retinue_plan=load_retinue_plan(),
        acceptance_check=fixture_acceptance(),
    )
    wrong_preset_run = apply_preset_to_run(wrong_preset_run, "all-anthropic")
    with pytest.raises(ValueError, match="INITIAL_RUN_MISMATCH"):
        replay_run_bundle(zero_turn_bundle, initial_run=wrong_preset_run)

    act = next_action(initial)
    assert act is not None
    non_empty_initial = observe(initial, reply(act))
    with pytest.raises(ValueError, match="INITIAL_RUN_MISMATCH"):
        replay_run_bundle(zero_turn_bundle, initial_run=non_empty_initial)


def test_partial_replay_declaration_and_enforcement():
    initial, _run, partial_bundle = _build_initial_and_recorded_bundle(steps=3)
    assert partial_bundle["partial_replay_allowed"] is True

    with pytest.raises(ValueError, match="PARTIAL_REPLAY_FORBIDDEN"):
        replay_run_bundle(partial_bundle, initial_run=initial, allow_partial=False)

    replayed = replay_run_bundle(partial_bundle, initial_run=initial, allow_partial=True)
    assert len(replayed.observations) == 3


@pytest.mark.parametrize("invalid", ["false", "true", 0, 1, [], {}])
def test_partial_replay_override_requires_an_exact_boolean(invalid):
    initial, run, bundle = _build_initial_and_recorded_bundle(steps=3)
    with pytest.raises(ValueError, match="INVALID_ALLOW_PARTIAL"):
        pack_run_bundle(run, "cross-family", {}, [], allow_partial=invalid)
    with pytest.raises(ValueError, match="INVALID_ALLOW_PARTIAL"):
        replay_run_bundle(bundle, initial_run=initial, allow_partial=invalid)


# ---------------------------------------------------------------------------
# WOL-04: Concurrent cohort executor gate and mixed success/exception custody
# ---------------------------------------------------------------------------


def test_parallel_blind_cohort_dispatch_enforces_executor_gate():
    raw_plan = load_retinue_plan()
    schedule = load_retinue_schedule("full_blind", raw_plan)
    plan = raw_plan.model_copy(update={"schedule": schedule})
    run = _drive_to_first_blind_seat(plan, "test_executor_gate")

    def bad_mode_executor(act: TeamworkAction) -> TeamworkObservation:
        return reply(act)

    bad_mode_executor.execution_mode = "openrouter"  # type: ignore[attr-defined]
    with pytest.raises(ValueError, match="EXECUTOR_MISMATCH"):
        parallel_blind_cohort_dispatch(run, bad_mode_executor)

    no_feedback_run = run.model_copy(update={"feedback_policy": None})
    with pytest.raises(ValueError, match="LEGACY_FEEDBACK_READ_ONLY"):
        parallel_blind_cohort_dispatch(no_feedback_run, reply)


def test_parallel_blind_cohort_mixed_success_and_exception_preserves_order_and_accounting():
    raw_plan = load_retinue_plan()
    schedule = load_retinue_schedule("full_blind", raw_plan)
    plan = raw_plan.model_copy(update={"schedule": schedule})
    run = _drive_to_first_blind_seat(plan, "test_mixed_cohort_exceptions")

    expected_blind_roles = [
        "annushka", "polina", "bengalsky", "stravinsky", "liudmila",
        "levy_matvei", "aphranius", "pontius_pilate", "mark_ratslayer",
        "yeshua", "margarita", "abadonna", "master",
    ]
    failing_roles = {"bengalsky", "mark_ratslayer"}

    def mixed_executor(act: TeamworkAction) -> TeamworkObservation:
        role_idx = RETINUE_ROLE_ORDER.index(act.role_id)
        time.sleep((22 - role_idx) * 0.005)
        if act.role_id in failing_roles:
            raise RuntimeError(f"simulated worker crash for {act.role_id}")
        return reply(act, findings=(f"finding from {act.role_id}",))

    post_run = parallel_blind_cohort_dispatch(run, mixed_executor, max_workers=6)

    # First two blind seats (annushka, polina) succeeded; bengalsky failed and was recorded as blocked
    merged_cohort_obs = post_run.observations[7:]
    assert [o.metadata["role_id"] for o in merged_cohort_obs] == ["annushka", "polina", "bengalsky"]
    assert merged_cohort_obs[0].blocked is False
    assert merged_cohort_obs[0].findings == ("finding from annushka",)
    assert merged_cohort_obs[1].blocked is False
    assert merged_cohort_obs[1].findings == ("finding from polina",)
    assert merged_cohort_obs[2].blocked is True
    assert merged_cohort_obs[2].metadata["failure_code"] == "EXECUTOR_FAILED"
    assert "simulated worker crash for bengalsky" in merged_cohort_obs[2].metadata["error_message"]

    # Full cohort accounting and all 13 observations (successes + typed failures) in RETINUE_ROLE_ORDER
    report = post_run.cohort_dispatch
    assert report is not None
    assert report["dispatched_roles"] == expected_blind_roles
    assert report["retained_roles"] == ["annushka", "polina", "bengalsky"]
    assert report["failed_roles"] == ["bengalsky", "mark_ratslayer"]
    assert report["succeeded_roles"] == [r for r in expected_blind_roles if r not in failing_roles]
    assert report["charged_calls"] == 13
    assert report["retained_calls"] == 3
    assert report["speculative_calls"] == 10

    cohort_obs = report["observations"]
    assert [o.metadata["role_id"] for o in cohort_obs] == expected_blind_roles
    for obs in cohort_obs:
        role = obs.metadata["role_id"]
        if role in failing_roles:
            assert obs.blocked is True
            assert obs.metadata["failure_code"] == "EXECUTOR_FAILED"
        else:
            assert obs.blocked is False
            assert obs.findings == (f"finding from {role}",)


def test_ref_parallel_blind_cohort_dispatch_mixed_success_and_exception():
    pre_state = {"candidate": "def solve(): return 42"}
    cohort_roles = ["polina", "annushka", "koroviev"]

    def bad_polina(_state: dict[str, Any]) -> list[str]:
        raise ValueError("polina timeout")

    functions = {
        "koroviev": lambda _s: ["k_issue"],
        "annushka": lambda _s: ["a_issue"],
        "polina": bad_polina,
    }
    closed_roster = ("annushka", "koroviev", "polina", "woland")
    post_state, observations = ref_parallel_blind_cohort_dispatch(
        pre_cohort_state=pre_state,
        cohort_roles=cohort_roles,
        reviewer_functions=functions,
        closed_roster=closed_roster,
    )
    assert [o["role_id"] for o in observations] == ["annushka", "koroviev", "polina"]
    assert observations[0]["findings"] == ["a_issue"]
    assert observations[1]["findings"] == ["k_issue"]
    assert observations[2]["blocked"] is True
    assert observations[2]["failure_code"] == "EXECUTOR_FAILED"
    assert observations[2]["error_type"] == "ValueError"
    assert post_state["cohort_findings"] == ["a_issue", "k_issue"]


@pytest.mark.parametrize("failing_roles", [(), ("polina",), ("annushka", "polina")])
def test_reference_cohort_is_clean_only_when_every_reviewer_succeeds(failing_roles):
    def reviewer(role):
        def execute(_state):
            if role in failing_roles:
                raise RuntimeError("review unavailable")
            return []
        return execute

    roles = ("annushka", "polina")
    post_state, observations = ref_parallel_blind_cohort_dispatch(
        {}, list(roles), {role: reviewer(role) for role in roles}, roles,
    )
    assert post_state["cohort_findings"] == []
    assert post_state["cohort_clean"] is (not failing_roles)
    assert [obs["role_id"] for obs in observations if obs.get("blocked")] == list(failing_roles)


# ---------------------------------------------------------------------------
# WOL-05: Schedule-aware blind cohort exclusion and speculative call accounting
# ---------------------------------------------------------------------------


def test_blind_cohort_never_dispatches_explicit_off_or_untriggered_on_findings_seats():
    raw_plan = load_retinue_plan()
    spec = {
        "review_activation": "always",
        "review_view": "blind",
        "seats": {
            "polina": {"activation": "off", "view": "blind"},
            "stravinsky": {"activation": "on_findings", "view": "blind"},
            "mark_ratslayer": {"activation": "off", "view": "blind"},
        },
    }
    schedule = compile_schedule("mixed_blind", spec, RETINUE_ROLE_ORDER, RETINUE_ROLE_ORDER[:5])
    plan = raw_plan.model_copy(update={"schedule": schedule})

    # Case 1: No findings before blind cohort -> off seats (polina, mark_ratslayer) and on_findings (stravinsky) never dispatched
    run_clean = _drive_to_first_blind_seat(plan, "test_mixed_blind_clean")
    dispatched_clean: list[str] = []
    lock = threading.Lock()

    def tracking_executor(act: TeamworkAction) -> TeamworkObservation:
        with lock:
            dispatched_clean.append(act.role_id)
        return reply(act, findings=())

    post_clean = parallel_blind_cohort_dispatch(run_clean, tracking_executor)
    assert "polina" not in dispatched_clean, "Explicit off seat polina must never be dispatched"
    assert "mark_ratslayer" not in dispatched_clean, "Explicit off seat mark_ratslayer must never be dispatched"
    assert "stravinsky" not in dispatched_clean, "on_findings seat stravinsky must not be dispatched when cohort has no findings"

    report_clean = post_clean.cohort_dispatch
    assert report_clean is not None
    assert report_clean["charged_calls"] == 10
    assert report_clean["retained_calls"] == 10
    assert report_clean["speculative_calls"] == 0
    assert {"polina", "stravinsky", "mark_ratslayer"} <= set(report_clean["skipped_roles"])
    assert next_action(post_clean).role_id == "woland"

    # Case 2: Koroviev raises findings before blind cohort -> stravinsky (on_findings) IS dispatched, off seats still never dispatched
    run_flagged = _drive_to_first_blind_seat(plan, "test_mixed_blind_flagged", koroviev_findings=("koroviev found bug",))
    dispatched_flagged: list[str] = []

    def tracking_executor_flagged(act: TeamworkAction) -> TeamworkObservation:
        with lock:
            dispatched_flagged.append(act.role_id)
        return reply(act, findings=())

    post_flagged = parallel_blind_cohort_dispatch(run_flagged, tracking_executor_flagged)
    assert "stravinsky" in dispatched_flagged, "on_findings seat stravinsky must run when cohort already has findings"
    assert "polina" not in dispatched_flagged, "Explicit off seat polina must never be dispatched"
    assert "mark_ratslayer" not in dispatched_flagged, "Explicit off seat mark_ratslayer must never be dispatched"
    assert post_flagged.cohort_dispatch["charged_calls"] == 11
    assert post_flagged.cohort_dispatch["retained_calls"] == 11
    assert post_flagged.cohort_dispatch["speculative_calls"] == 0

    # Case 3: Mid-cohort finding from annushka activates on_findings seat stravinsky and merges all subsequent blind seats
    run_mid = _drive_to_first_blind_seat(plan, "test_mixed_blind_mid_finding")
    dispatched_mid: list[str] = []

    def tracking_executor_mid(act: TeamworkAction) -> TeamworkObservation:
        with lock:
            dispatched_mid.append(act.role_id)
        findings = ("annushka found bug",) if act.role_id == "annushka" else ()
        return reply(act, findings=findings)

    post_mid = parallel_blind_cohort_dispatch(run_mid, tracking_executor_mid)
    assert "stravinsky" in dispatched_mid
    assert "polina" not in dispatched_mid
    assert "mark_ratslayer" not in dispatched_mid
    assert post_mid.cohort_dispatch["charged_calls"] == 11
    assert post_mid.cohort_dispatch["retained_calls"] == 11
    assert post_mid.cohort_dispatch["speculative_calls"] == 0
    assert next_action(post_mid).role_id == "woland"


def test_blind_cohort_repair_cohort_exclusion_and_quorum_speculation_accounting():
    raw_plan = load_retinue_plan()
    schedule = load_retinue_schedule("quorum3_blind", raw_plan)
    plan = raw_plan.model_copy(update={"schedule": schedule})

    # Cohort 1: polina raises a finding; quorum3_blind speculatively dispatches 13 blind seats
    run = _drive_to_first_blind_seat(plan, "test_repair_cohort_blind")
    cohort1_dispatched: list[str] = []
    lock = threading.Lock()

    def cohort1_executor(act: TeamworkAction) -> TeamworkObservation:
        with lock:
            cohort1_dispatched.append(act.role_id)
        findings = ("polina defect",) if act.role_id == "polina" else ()
        return reply(act, findings=findings)

    run = parallel_blind_cohort_dispatch(run, cohort1_executor)
    report1 = run.cohort_dispatch
    assert report1 is not None
    # Koroviev (clean=1), Annushka (clean=2), Polina (finding -> clean=0), Bengalsky (1), Stravinsky (2), Liudmila (3 -> quorum)
    assert report1["charged_calls"] == 13
    assert report1["retained_roles"] == ["annushka", "polina", "bengalsky", "stravinsky", "liudmila"]
    assert report1["retained_calls"] == 5
    assert report1["speculative_calls"] == 8

    # Advance through Woland (review), Margarita (repair), and Koroviev (cohort 2 chain review) to cohort 2 blind review
    while True:
        act = next_action(run)
        assert act is not None
        if act.kind == "review" and plan.schedule.policy(act.role_id).view == "blind":
            break
        obs = reply(act, content="def cand(): return 43" if act.kind == "repair" else "")
        run = observe(run, obs)

    # In cohort 2, repair_cohort='always_and_finders' excludes every blind seat except 'polina' (the prior finder)
    cohort2_dispatched: list[str] = []

    def cohort2_executor(act: TeamworkAction) -> TeamworkObservation:
        with lock:
            cohort2_dispatched.append(act.role_id)
        return reply(act, findings=())

    run = parallel_blind_cohort_dispatch(run, cohort2_executor)
    assert cohort2_dispatched == ["polina"], "Repair cohort must dispatch only prior finder polina among blind seats"
    report2 = run.cohort_dispatch
    assert report2 is not None
    assert report2["dispatched_roles"] == ["polina"]
    assert report2["retained_roles"] == ["polina"]
    assert report2["charged_calls"] == 1
    assert report2["retained_calls"] == 1
    assert report2["speculative_calls"] == 0
    assert next_action(run).role_id == "woland"


def test_combined_brief1_yardstick_and_brief5_teamwork_custody_integration(tmp_path):
    """Combined integration check across Brief 1 (yardstick.py) and Brief 5 (teamwork/run.py)."""
    from decimal import Decimal
    from fractions import Fraction

    from omega_engine_woland.use_cases.yardstick import (
        SeatContribution,
        Trial,
        distance_to_reference,
        measure_loop_defect_reduction,
        operad_retirement_audit,
        operad_yield_per_dollar,
        pareto_frontier,
        promote_candidate_operand,
        record_schedule_telemetry,
        seat_value,
        summarize,
        thompson_sampling_schedule,
    )

    initial, completed, bundle = _build_initial_and_recorded_bundle(steps=5)
    inspection = inspect_run_bundle(bundle)
    assert inspection["status"] == "VERIFIED"
    assert inspection["custody_status"] == "BOUND"
    assert inspection["verified"] is True
    assert verify_run_bundle(bundle) is True
    replayed = replay_run_bundle(bundle, initial_run=initial)
    assert len(replayed.observations) == len(completed.observations)

    loop_metrics = measure_loop_defect_reduction({
        "status": "CLEAN_PASS",
        "rounds_executed": 2,
        "initial_defects": 3,
        "final_defects": 0,
        "defect_reduction": 3,
    })
    assert loop_metrics["loop_status"] == "CLEAN_PASS"
    assert loop_metrics["defect_reduction"] == 3
    assert loop_metrics["resolved_all"] is True

    trials = [
        Trial.from_run(
            completed,
            arm="retinue_bundle",
            task="task_1",
            success=True,
            cost_usd=Decimal("0.12"),
            wall_seconds=14,
            tokens=180,
            initial_defects=loop_metrics["initial_defects"],
            final_defects=loop_metrics["final_defects"],
            defect_reduction=loop_metrics["defect_reduction"],
            rounds_executed=loop_metrics["rounds_executed"],
            loop_status=loop_metrics["loop_status"],
            preset=bundle["preset"],
            bundle_digest=bundle["bundle_digest"],
        ),
        Trial("retinue_bundle", "task_2", True, Decimal("0.18"), 16, 220, defect_reduction=1, rounds_executed=1),
        Trial("single_seat", "task_1", True, Decimal("0.08"), 10, 110),
        Trial("single_seat", "task_2", False, Decimal("0.09"), 12, 130),
    ]
    stats = summarize(trials)
    assert stats["retinue_bundle"].rate == Fraction(1, 1)
    assert stats["retinue_bundle"].total_defect_reduction == 4
    assert stats["retinue_bundle"].mean_defect_reduction == Fraction(2, 1)
    assert stats["single_seat"].rate == Fraction(1, 2)
    frontier = pareto_frontier(stats)
    assert frontier == ["retinue_bundle", "single_seat"]
    gap = distance_to_reference(trials, "retinue_bundle", "single_seat")
    assert gap["shared_tasks"] == 2 and gap["rate_difference"] == Fraction(1, 2)

    seats = [
        SeatContribution("koroviev", "review", ("Off by one", "Missing case"), Decimal("0.02")),
        SeatContribution("polina", "review", ("off by one",), Decimal("0.03")),
    ]
    rows = {row["role_id"]: row for row in seat_value([seats])}
    assert rows["koroviev"]["unique_findings"] == 1 and rows["polina"]["unique_findings"] == 0

    telemetry = record_schedule_telemetry(
        bundle["run_id"],
        bundle["preset"],
        seats,
        resolved_obstructions=("OBS-01",),
    )
    assert telemetry["run_id"] == bundle["run_id"]
    assert telemetry["schedule"] == bundle["preset"]
    assert telemetry["total_cost_usd"] == "0.050000"
    assert telemetry["resolved_obstructions"] == ["OBS-01"]
    assert len(telemetry["seat_value"]) == 2

    yield_per_usd = operad_yield_per_dollar(1, telemetry["total_cost_usd"])
    assert yield_per_usd == Fraction(20, 1)
    promotion = promote_candidate_operand(
        {"operand_id": "op_koroviev_polina", "composition": ["koroviev", "polina"]},
        baseline_yield=Fraction(10, 1),
        trial_yield=yield_per_usd,
    )
    assert promotion["promoted"] is True
    assert promotion["disposition"] == "ADMITTED_OPERAND"
    active_ops, retired_ops = operad_retirement_audit([
        {"operad_id": "op_koroviev_polina", "eval_runs": 3, "yield_per_dollar": yield_per_usd},
        {"operad_id": "op_stale", "eval_runs": 3, "yield_per_dollar": 0},
    ])
    assert active_ops == ["op_koroviev_polina"]
    assert retired_ops == ["op_stale"]

    selected = thompson_sampling_schedule(
        ("cross-family", "lean"),
        {
            "cross-family": {"successes": 4, "failures": 1, "mean_cost_usd": "0.15"},
            "lean": {"successes": 1, "failures": 4, "mean_cost_usd": "0.08"},
        },
        random_seed=7,
    )
    assert selected in ("cross-family", "lean")


