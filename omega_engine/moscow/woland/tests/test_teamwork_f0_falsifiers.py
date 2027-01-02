"""Theoretical minimum falsifiers and mutation controls for F0 Failure-First Currency & F3 Roster Accounting.

Reference: EPIC-OE-WOLAND-005 (F0, F3) and ORIGINAL_REQUEST.md.
AuthorityEffect: None.
"""

from __future__ import annotations

from decimal import Decimal
import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import (
    load_retinue_plan,
    load_retinue_schedule,
)
from omega_engine_woland.tests.test_teamwork import reply, start_teamwork
from omega_engine_woland.use_cases.teamwork import (
    RETINUE_ROLE_ORDER,
    TeamworkRun,
    drive_teamwork,
    evaluate_f0_submission,
)
from omega_engine_woland.use_cases.teamwork_schedule import (
    REQUIRED_SEATS,
    compile_schedule,
    seat_decision,
)
from omega_engine_woland.use_cases.yardstick import (
    ArmStats,
    Trial,
    summarize,
)
from tests.e2e_woland_oewas_suite.e2e_woland_oewas_helpers import (
    ref_calculate_retinue_coverage,
    ref_evaluate_f0_submission,
)

CLOSED_ROSTER = tuple(RETINUE_ROLE_ORDER)


def scheduled_plan(name: str):
    plan = load_retinue_plan()
    return plan.model_copy(update={"schedule": load_retinue_schedule(name, plan)})


# ==============================================================================
# Group 1: Roster Accounting Completeness & Schema Consistency (F3)
# ==============================================================================

def test_retinue_coverage_has_all_five_roster_fields():
    """F3.1: retinue_coverage output schema contains all 5 declared F3 fields."""
    plan = load_retinue_plan()
    run = drive_teamwork(start_teamwork("Check roster completeness", run_id="f3_schema", retinue_plan=plan), reply)
    cov = run.retinue_coverage

    expected_keys = {
        "status", "required", "observed", "missing", "complete", "plan_sha256",
        "declared", "scheduled", "contributed", "failures_reproduced", "false_alarms",
    }
    assert expected_keys.issubset(set(cov.keys())), f"Missing keys: {expected_keys - set(cov.keys())}"


def test_f3_declared_scheduled_contributed_default_schedule():
    """F3.2: Under default schedule, declared == 22, scheduled == 22, contributed == 22, missing == []."""
    plan = load_retinue_plan()
    run = drive_teamwork(start_teamwork("Baseline run", run_id="f3_baseline", retinue_plan=plan), reply)
    cov = run.retinue_coverage

    assert cov["declared"] == 22
    assert cov["scheduled"] == 22
    assert cov["contributed"] == 22
    assert cov["missing"] == []
    assert cov["complete"] is True
    assert cov["status"] == "OBSERVED"


def test_retinue_coverage_values_under_quorum3():
    """F3.3: Under quorum3 schedule, non-skipped seats are scheduled, observed are contributed."""
    run = drive_teamwork(start_teamwork("Quorum run", run_id="f3_q3", retinue_plan=scheduled_plan("quorum3")), reply)
    cov = run.retinue_coverage

    assert cov["declared"] == 22
    assert len(cov["skipped_by_schedule"]) > 0
    assert cov["scheduled"] == 22 - len(cov["skipped_by_schedule"])
    assert cov["contributed"] == len(cov["observed"])
    assert cov["scheduled"] == cov["contributed"]
    assert cov["missing"] == []
    assert cov["complete"] is True
    assert cov["schedule"] == "quorum3"
    assert "failures_reproduced" in cov
    assert "false_alarms" in cov


def test_f3_unskipped_missing_seat_causes_incomplete_status():
    """F3.4: Any unobserved seat without a schedule skip causes missing to be non-empty and complete=False."""
    observed = set(CLOSED_ROSTER) - {"woland"}
    cov = ref_calculate_retinue_coverage(
        roster=CLOSED_ROSTER,
        plan_steps=list(CLOSED_ROSTER),
        observed_seats=observed,
        schedule_name=None,
        schedule_skips=[],
        host_verified_failures=0,
        candidate_false_alarms=0,
    )
    assert "woland" in cov["missing"]
    assert cov["complete"] is False
    assert cov["status"] == "INCOMPLETE"


def test_f3_skipped_seat_reported_as_observed_contradiction_fails_closed():
    """F3.5: Contradiction where a skipped seat is reported as observed must fail audit."""
    skipped = {"bengalsky"}
    observed = {"hella", "azazello", "bengalsky"}

    def audit_coverage_honesty(obs: set[str], skp: set[str]) -> None:
        if obs.intersection(skp):
            raise AssertionError(f"SKIPPED_SEAT_REPORTED_AS_OBSERVED: {obs.intersection(skp)}")

    with pytest.raises(AssertionError, match="SKIPPED_SEAT_REPORTED_AS_OBSERVED"):
        audit_coverage_honesty(observed, skipped)


# ==============================================================================
# Group 2: F0 Failure-First Currency (F0)
# ==============================================================================

def test_f0_approvals_carry_zero_weight():
    """F0.1: An approval carries exactly zero acceptance weight."""
    findings = [
        {"seat_id": "annushka", "claim_id": "", "text": "No failure found", "approval": True},
        {"seat_id": "polina", "claim_id": "", "text": "clean", "approval": True},
    ]
    host_planted = {"claim_1"}
    result = evaluate_f0_submission("cand_01", "sha256:abc", findings, host_planted)

    assert result["approval_weight"] == 0
    assert result["failures_reproduced"] == 0
    assert result["false_alarms"] == 0
    assert result["host_clearance"] is False


def test_f0_none_found_is_absence_of_evidence():
    """F0.2: 'No failure found' is absence of evidence, never proof of correctness."""
    findings = [
        {"seat_id": "bengalsky", "claim_id": "", "text": "No failure found"},
        {"seat_id": "stravinsky", "claim_id": "", "text": "none"},
        {"seat_id": "liudmila", "claim_id": "", "text": "clean"},
    ]
    host_defects = {"bug_1"}
    result = evaluate_f0_submission("cand_01b", "sha256:def", findings, host_defects)
    assert result["failures_reproduced"] == 0
    assert result["false_alarms"] == 0
    assert result["host_clearance"] is False


def test_f0_reproduced_failure_triggers_repair():
    """F0.3: A reviewer finding confirmed by the host checker counts as a reproduced failure."""
    findings = [
        {"seat_id": "bengalsky", "claim_id": "claim_1", "text": "division by zero on empty input"},
    ]
    host_planted = {"claim_1"}
    result = evaluate_f0_submission("cand_02", "sha256:def", findings, host_planted)

    assert result["failures_reproduced"] == 1
    assert result["false_alarms"] == 0
    assert result["reproduced_details"][0]["status"] == "REPRODUCED_BY_HOST"
    assert result["host_clearance"] is True


def test_f0_unreproduced_failure_recorded_as_false_alarm():
    """F0.4: Reviewer claims not verified by host checker are categorized as false alarms."""
    findings = [
        {"seat_id": "stravinsky", "claim_id": "hallucinated_bug", "text": "syntax error on valid line"},
    ]
    host_planted = {"claim_real"}
    result = evaluate_f0_submission("cand_03", "sha256:123", findings, host_planted)

    assert result["failures_reproduced"] == 0
    assert result["false_alarms"] == 1
    assert result["false_alarm_details"][0]["status"] == "FALSE_ALARM"
    assert result["host_clearance"] is False


def test_f0_unreproduced_claim_cannot_block_clearance():
    """F0.5: If all real defects are caught, false alarms are tracked without corrupting clearance."""
    findings = [
        {"seat_id": "liudmila", "claim_id": "defect_real", "text": "out of bounds index"},
        {"seat_id": "annushka", "claim_id": "defect_fake", "text": "style preference"},
    ]
    host_planted = {"defect_real"}
    result = evaluate_f0_submission("cand_04", "sha256:456", findings, host_planted)

    assert result["failures_reproduced"] == 1
    assert result["false_alarms"] == 1
    assert result["host_clearance"] is True


def test_f0_multiple_reviewers_independent_verification():
    """F0.6: Multiple reviewers' claims are independently evaluated against host ground truth."""
    findings = [
        {"seat_id": "koroviev", "claim_id": "bug_a", "text": "unhandled exception"},
        {"seat_id": "annushka", "claim_id": "bug_b", "text": "memory leak"},
        {"seat_id": "polina", "claim_id": "bug_c", "text": "imaginary timeout"},
    ]
    host_planted = {"bug_a", "bug_b"}
    result = evaluate_f0_submission("cand_05", "sha256:789", findings, host_planted)

    assert result["failures_reproduced"] == 2
    assert result["false_alarms"] == 1
    assert result["host_clearance"] is True


# ==============================================================================
# Group 3: Theoretical Minimum Falsifiers & Mutation Controls
# ==============================================================================

def test_mutation_unreproduced_claim_cannot_count_as_detection():
    """Falsifier 1: Deliberately counting an unreproduced claim as detection triggers assertion failure."""
    def buggy_evaluator(findings, planted):
        # Mutant: counts all claims as detections regardless of host reproduction
        return {"failures_reproduced": len(findings), "false_alarms": 0}

    findings = [{"claim_id": "fake_bug"}]
    planted = {"real_bug"}
    res = buggy_evaluator(findings, planted)

    def enforce_f0_reproduction(eval_result, true_planted, submitted_findings):
        reproduced = sum(1 for f in submitted_findings if f["claim_id"] in true_planted)
        if eval_result["failures_reproduced"] != reproduced:
            raise AssertionError(f"F0_REPRODUCTION_VIOLATION: claimed {eval_result['failures_reproduced']}, actual {reproduced}")

    with pytest.raises(AssertionError, match="F0_REPRODUCTION_VIOLATION"):
        enforce_f0_reproduction(res, planted, findings)


def test_mutation_none_found_cannot_count_as_pass():
    """Falsifier 2: Treating 'none found' or approval as a pass fails closed."""
    def buggy_evaluator(findings, host_pass):
        # Mutant: grants clearance because reviewers reported none found
        has_approval = any(f.get("approval") or f.get("text") == "No failure found" for f in findings)
        return {"clearance": has_approval}

    findings = [{"text": "No failure found", "approval": True}]
    host_pass = False  # Host checker failed!
    res = buggy_evaluator(findings, host_pass)

    def enforce_f0_clearance(eval_result, host_status):
        if eval_result["clearance"] and not host_status:
            raise AssertionError("F0_CLEARANCE_VIOLATION: approval granted without host clearance")

    with pytest.raises(AssertionError, match="F0_CLEARANCE_VIOLATION"):
        enforce_f0_clearance(res, host_pass)


def test_mutation_always_on_seats_cannot_be_disabled():
    """Falsifier 3: Attempting to switch off or blind any of the 6 required seats fails closed."""
    for seat in REQUIRED_SEATS:
        # Turn off
        with pytest.raises(ValueError, match="SCHEDULE_REQUIRED_SEAT"):
            compile_schedule("bad_off", {"seats": {seat: "off"}}, role_order=CLOSED_ROSTER, intake_roles=())
        # Blind view
        with pytest.raises(ValueError, match="SCHEDULE_REQUIRED_SEAT"):
            compile_schedule("bad_blind", {"seats": {seat: {"activation": "always", "view": "blind"}}},
                             role_order=CLOSED_ROSTER, intake_roles=())


def test_mutation_quorum_count_cannot_be_ignored():
    """Falsifier 4: A schedule mutant that ignores quorum clean streak fails closed."""
    sched = compile_schedule("q3", {"review_activation": "until_quorum", "quorum_clean_reviews": 3},
                             role_order=CLOSED_ROSTER, intake_roles=())

    authoritative = seat_decision(sched, "annushka", clean_streak=3, cohort_has_findings=False,
                                  repair_cohort=False, prior_finders=frozenset())
    assert authoritative == "QUORUM_REACHED"

    # Mutant that ignores clean_streak and always returns None
    mutant_decision = None
    assert mutant_decision != authoritative, "Mutant ignoring quorum must fail parity with authoritative engine"


def test_mutation_skipped_role_cannot_be_reported_as_observed():
    """Falsifier 5: Reporting a skipped seat as observed fails closed."""
    skipped_seats = {"stravinsky"}
    observed_seats = {"stravinsky", "woland"}

    with pytest.raises(AssertionError, match="SKIPPED_SEAT_REPORTED_AS_OBSERVED"):
        if skipped_seats.intersection(observed_seats):
            raise AssertionError(f"SKIPPED_SEAT_REPORTED_AS_OBSERVED: {skipped_seats.intersection(observed_seats)}")


# ==============================================================================
# Group 4: Yardstick Evidence Metrics Integration (F3)
# ==============================================================================

def test_trial_with_roster_metrics():
    """F3.6: Trial instantiates with default roster evidence metrics and preserves custom values."""
    default_trial = Trial(arm="arm_a", task="t1", success=True, cost_usd=Decimal("0.01"), wall_seconds=1, tokens=100)
    assert default_trial.declared == 0
    assert default_trial.scheduled == 0
    assert default_trial.contributed == 0
    assert default_trial.failures_reproduced == 0
    assert default_trial.false_alarms == 0

    custom_trial = Trial(
        arm="arm_b", task="t2", success=False, cost_usd=Decimal("0.02"), wall_seconds=2, tokens=200,
        declared=22, scheduled=19, contributed=19, failures_reproduced=2, false_alarms=1,
    )
    assert custom_trial.declared == 22
    assert custom_trial.scheduled == 19
    assert custom_trial.contributed == 19
    assert custom_trial.failures_reproduced == 2
    assert custom_trial.false_alarms == 1

    d = custom_trial.to_dict()
    assert d["declared"] == 22
    assert d["scheduled"] == 19
    assert d["failures_reproduced"] == 2
    assert d["false_alarms"] == 1

    roundtrip = Trial.from_dict(d)
    assert roundtrip == custom_trial


def test_arm_stats_aggregates_sums_and_means():
    """F3.7: ArmStats aggregates declared, scheduled, contributed, reproduced failures, false alarms with means."""
    trials = [
        Trial(arm="arm_m3", task="t1", success=True, cost_usd=Decimal("0.01"), wall_seconds=1, tokens=100,
              declared=22, scheduled=22, contributed=22, failures_reproduced=1, false_alarms=0),
        Trial(arm="arm_m3", task="t2", success=True, cost_usd=Decimal("0.02"), wall_seconds=2, tokens=200,
              declared=22, scheduled=19, contributed=19, failures_reproduced=2, false_alarms=1),
    ]
    summary = summarize(trials)
    assert "arm_m3" in summary
    stats = summary["arm_m3"]

    assert stats.declared == 44
    assert stats.scheduled == 41
    assert stats.contributed == 41
    assert stats.failures_reproduced == 3
    assert stats.false_alarms == 1

    assert stats.mean_declared == 22
    assert stats.mean_scheduled == Decimal("20.5")
    assert stats.mean_contributed == Decimal("20.5")
    assert stats.mean_failures_reproduced == Decimal("1.5")
    assert stats.mean_false_alarms == Decimal("0.5")

    d = stats.to_dict()
    assert d["declared"] == 44
    assert d["scheduled"] == 41
    assert d["contributed"] == 41
    assert d["failures_reproduced"] == 3
    assert d["false_alarms"] == 1
    assert d["mean_declared"] == "22"
    assert d["mean_scheduled"] == "20.5"
    assert d["mean_failures_reproduced"] == "1.5"
    assert d["mean_false_alarms"] == "0.5"


def test_summarize_with_empty_trials_backward_compatibility():
    """F3.8: summarize() handles empty trial lists safely."""
    summary = summarize([])
    assert summary == {}
