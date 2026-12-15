"""The yardstick's statistics on hand-computed cases (EPIC-OE-WOLAND-005 Y2/Y4)."""

from decimal import Decimal
from fractions import Fraction

import pytest

from omega_engine_woland.use_cases.yardstick import (
    ArmStats,
    SeatContribution,
    Trial,
    distance_to_reference,
    mcnemar_exact,
    pareto_frontier,
    render_exact,
    seat_value,
    summarize,
    wilson_interval,
)


def trial(arm, task, ok, cost="0.1", wall=10, tokens=100):
    return Trial(arm=arm, task=task, success=ok, cost_usd=Decimal(cost), wall_seconds=wall, tokens=tokens)


@pytest.mark.parametrize(
    "wins,n,low,high",
    [
        (0, 10, Fraction(0), Fraction("0.2775")),
        (10, 10, Fraction("0.7225"), Fraction(1)),
        (5, 10, Fraction("0.2366"), Fraction("0.7634")),
        (1, 1, Fraction("0.2065"), Fraction(1)),
    ],
)
def test_wilson_matches_published_values(wins, n, low, high):
    lo, hi = wilson_interval(wins, n)
    assert isinstance(lo, Fraction) and isinstance(hi, Fraction)
    assert abs(lo - low) < Fraction(1, 10000) and abs(hi - high) < Fraction(1, 10000)


@pytest.mark.parametrize("bad", [(-1, 3), (4, 3), (True, 3)])
def test_wilson_refuses_impossible_counts(bad):
    with pytest.raises(ValueError, match="WILSON_COUNTS_INVALID"):
        wilson_interval(*bad)


def test_summary_reports_cost_and_time_per_correct_answer():
    stats = summarize([trial("a", "t1", True, "0.30", 10), trial("a", "t2", False, "0.10", 30)])["a"]
    assert (stats.trials, stats.successes, stats.rate) == (2, 1, Fraction(1, 2))
    assert isinstance(stats.rate, Fraction)
    assert stats.mean_cost_usd == Decimal("0.20") and stats.cost_per_success_usd == Decimal("0.40")
    assert stats.median_wall_seconds == Fraction(20) and stats.wall_per_success_seconds == Fraction(40)
    assert summarize([trial("z", "t", False)])["z"].cost_per_success_usd is None


def test_mcnemar_exact_on_discordant_pairs():
    assert mcnemar_exact(0, 0) == Fraction(1)
    assert mcnemar_exact(0, 5) == Fraction(1, 16)
    assert mcnemar_exact(3, 3) == Fraction(1)
    assert mcnemar_exact(1, 9) == Fraction(22, 1024)


def test_distance_uses_only_tasks_both_arms_ran():
    trials = [trial("w", "t1", True, "1.0", 100), trial("w", "t2", False, "1.0", 100),
              trial("ref", "t1", True, "0.1", 10), trial("ref", "t2", True, "0.1", 10),
              trial("ref", "t3", True, "0.1", 10)]
    gap = distance_to_reference(trials, "w", "ref")
    assert gap["shared_tasks"] == 2 and gap["rate_difference"] == Fraction(-1, 2)
    assert (gap["only_arm_correct"], gap["only_reference_correct"]) == (0, 1)
    assert gap["cost_ratio"] == Fraction(10) and gap["wall_ratio"] == Fraction(10)
    assert distance_to_reference(trials, "w", "missing")["shared_tasks"] == 0


def test_pareto_keeps_only_undominated_arms():
    stats = summarize([trial("cheap", "t", True, "0.01", 5), trial("dear", "t", True, "1.0", 50),
                       trial("wrong", "t", False, "0.001", 1)])
    assert pareto_frontier(stats) == ["cheap", "wrong"]


def test_seat_value_credits_only_findings_no_other_seat_raised():
    run = [SeatContribution("a", "review", ("Off by one", "Missing case"), Decimal("0.02")),
           SeatContribution("b", "review", ("off by one ",), Decimal("0.03")),
           SeatContribution("c", "review", (), Decimal("0.05"))]
    rows = {row["role_id"]: row for row in seat_value([run])}
    assert rows["a"]["unique_findings"] == 1 and rows["a"]["findings"] == 2
    assert rows["b"]["unique_findings"] == 0 and rows["c"]["cost_per_unique_finding_usd"] is None
    assert rows["a"]["cost_per_unique_finding_usd"] == "0.020000"


def test_seat_value_counts_a_repeated_finding_once_per_seat_and_run():
    run = [SeatContribution("koroviev", "review", ("Off by one",), Decimal("0.01")),
           SeatContribution("koroviev", "learning_review", ("off by one",), Decimal("0.01"))]
    row = seat_value([run])[0]
    assert (row["calls"], row["findings"], row["unique_findings"]) == (2, 1, 1)


def test_distance_pairs_every_repeat_not_only_the_first():
    trials = [trial("w", "t", ok) for ok in (True, True, True)] + [trial("ref", "t", ok) for ok in (False, False, True)]
    gap = distance_to_reference(trials, "w", "ref")
    assert gap["pairs"] == 3 and (gap["only_arm_correct"], gap["only_reference_correct"]) == (2, 0)
    assert gap["rate_difference"] == Fraction(2, 3)


def test_yardstick_refuses_float_inputs_without_fallback():
    with pytest.raises(ValueError, match="TRIAL_WALL_SECONDS_NOT_EXACT"):
        Trial(arm="a", task="t", success=True, cost_usd=Decimal("0.1"), wall_seconds=1.5, tokens=10)
    with pytest.raises(ValueError, match="WILSON_Z_NOT_EXACT"):
        wilson_interval(1, 2, z=1.96)
    with pytest.raises(ValueError, match="ARM_STATS_RATE_NOT_EXACT"):
        ArmStats(
            arm="a",
            trials=1,
            successes=1,
            rate=0.5,
            rate_low=Fraction(0),
            rate_high=Fraction(1),
            mean_cost_usd=Decimal("0.1"),
            cost_per_success_usd=Decimal("0.1"),
            median_wall_seconds=Fraction(1),
            wall_per_success_seconds=Fraction(1),
            mean_tokens=Fraction(10),
        )


def test_wol_01_trial_refuses_string_boolean_success():
    for bad_success in ("false", "true", 1, 0, None):
        with pytest.raises(ValueError, match="TRIAL_SUCCESS_INVALID"):
            Trial(arm="a", task="t", success=bad_success, cost_usd=Decimal("0.01"), wall_seconds=1, tokens=10)
        with pytest.raises(ValueError, match="TRIAL_SUCCESS_INVALID"):
            Trial.from_dict({
                "arm": "a",
                "task": "t",
                "success": bad_success,
                "cost_usd": "0.01",
                "wall_seconds": "1",
                "tokens": 10,
            })
    for bad_tokens in (True, False, 1.5, "10", -1):
        with pytest.raises(ValueError, match="TRIAL_TOKENS_INVALID"):
            Trial(arm="a", task="t", success=True, cost_usd=Decimal("0.01"), wall_seconds=1, tokens=bad_tokens)
        with pytest.raises(ValueError, match="TRIAL_TOKENS_INVALID"):
            Trial.from_dict({
                "arm": "a",
                "task": "t",
                "success": True,
                "cost_usd": "0.01",
                "wall_seconds": "1",
                "tokens": bad_tokens,
            })
    with pytest.raises(ValueError, match="TRIAL_COST_USD_NEGATIVE"):
        Trial(arm="a", task="t", success=True, cost_usd=Decimal("-0.01"), wall_seconds=1, tokens=10)
    with pytest.raises(ValueError, match="TRIAL_WALL_SECONDS_NEGATIVE"):
        Trial(arm="a", task="t", success=True, cost_usd=Decimal("0.01"), wall_seconds=-1, tokens=10)
    with pytest.raises(ValueError, match="SEAT_COST_USD_NEGATIVE"):
        SeatContribution("a", "review", (), Decimal("-0.01"))


def test_wol_02_render_exact_preserves_long_terminating_decimal():
    x = Fraction(100000000000000000000000000001, 10**30)
    rendered = render_exact(x)
    assert rendered == "0.100000000000000000000000000001"
    assert Fraction(rendered) == x

