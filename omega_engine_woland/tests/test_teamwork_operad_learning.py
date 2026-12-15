"""Unit tests for EPIC-OE-WOLAND-005 workstreams F6, L1-L3, and S6.

AuthorityEffect: None.
"""

from __future__ import annotations

from decimal import Decimal

import pytest

from omega_engine_woland.infrastructure.prompt_family_binder import (
    attach_failure_to_prompt_family,
)
from omega_engine_woland.use_cases.teamwork_schedule import select_schedule_thompson
from omega_engine_woland.use_cases.yardstick import (
    SeatContribution,
    operad_retirement_audit,
    operad_yield_per_dollar,
    promote_candidate_operand,
    record_schedule_telemetry,
    thompson_sampling_schedule,
)


def test_f6_reproduced_failure_attaches_and_unreproduced_is_refused():
    store: dict = {}
    entry = attach_failure_to_prompt_family(
        store,
        {
            "family_id": "woland_review_v1",
            "seat_id": "annushka",
            "text": "Off-by-one boundary error on empty slice",
            "witness": "IndexError at line 19",
            "reproduced_by_host": True,
        },
    )
    assert entry["status"] == "CANDIDATE_ANTIBODY"
    assert entry["human_thymus_admitted"] is False
    assert entry["seat_id"] == "annushka"
    assert len(store["woland_review_v1"]) == 1

    with pytest.raises(ValueError, match="UNREPRODUCED_FAILURE_CANNOT_ATTACH"):
        attach_failure_to_prompt_family(
            store,
            {
                "family_id": "woland_review_v1",
                "seat_id": "polina",
                "text": "Unconfirmed claim",
                "reproduced_by_host": False,
            },
        )


def test_l1_record_schedule_telemetry_captures_seat_value_and_obstructions():
    contributions = [
        SeatContribution(
            role_id="annushka",
            phase="review",
            findings=("defect_a", "defect_b"),
            cost_usd=Decimal("0.004"),
        ),
        SeatContribution(
            role_id="polina",
            phase="review",
            findings=("defect_b",),
            cost_usd=Decimal("0.002"),
        ),
    ]
    rec = record_schedule_telemetry(
        run_id="run-001",
        schedule="quorum3",
        contributions=contributions,
        resolved_obstructions=("OBST_BOUNDARY_01",),
    )
    assert rec["run_id"] == "run-001"
    assert rec["schedule"] == "quorum3"
    assert rec["total_cost_usd"] == "0.006000"
    assert rec["resolved_obstructions"] == ["OBST_BOUNDARY_01"]
    annushka = next(r for r in rec["seat_value"] if r["role_id"] == "annushka")
    assert annushka["unique_findings"] == 1


def test_l2_thompson_sampling_selects_high_correctness_per_cost_schedule():
    schedules = ("quorum3", "core", "full_blind")
    history = {
        "quorum3": {"successes": 48, "failures": 2, "mean_cost_usd": Decimal("0.05")},
        "core": {"successes": 8, "failures": 35, "mean_cost_usd": Decimal("0.04")},
        "full_blind": {"successes": 45, "failures": 5, "mean_cost_usd": Decimal("0.45")},
    }
    assert thompson_sampling_schedule(schedules, history, random_seed=42) == "quorum3"
    assert select_schedule_thompson(schedules, history, random_seed=42) == "quorum3"

    with pytest.raises(ValueError, match="SCHEDULE_CANDIDATES_EMPTY"):
        thompson_sampling_schedule((), history)


def test_l3_promote_candidate_operand_gates_on_yardstick_delta():
    candidate = {"operand_id": "op_quorum_repair", "composition": ["koroviev", "annushka"]}
    promoted = promote_candidate_operand(
        candidate, baseline_yield=Decimal("0.50"), trial_yield=Decimal("0.58"), threshold_delta=Decimal("0.05")
    )
    assert promoted["promoted"] is True
    assert promoted["disposition"] == "ADMITTED_OPERAND"

    retained = promote_candidate_operand(
        candidate, baseline_yield=Decimal("0.50"), trial_yield=Decimal("0.52"), threshold_delta=Decimal("0.05")
    )
    assert retained["promoted"] is False
    assert retained["disposition"] == "RETAINED_CANDIDATE"

    # Exactly at the threshold promotes with no epsilon; a float is refused, not rounded.
    edge = promote_candidate_operand(
        candidate, baseline_yield="0.50", trial_yield="0.55", threshold_delta="0.05"
    )
    assert edge["promoted"] is True and edge["yield_delta"] == "0.05"
    with pytest.raises(ValueError, match="OPERAND_TRIAL_YIELD_NOT_EXACT"):
        promote_candidate_operand(candidate, baseline_yield="0.5", trial_yield=0.55)


def test_l2_thompson_sampling_is_exact_and_replays_from_seed():
    history = {
        "a": {"successes": 3, "failures": 3, "mean_cost_usd": Decimal("0.10")},
        "b": {"successes": 3, "failures": 3, "mean_cost_usd": Decimal("0.10")},
    }
    picks = [thompson_sampling_schedule(("a", "b"), history, random_seed=s) for s in range(40)]
    assert picks == [thompson_sampling_schedule(("a", "b"), history, random_seed=s) for s in range(40)]
    assert set(picks) == {"a", "b"}
    with pytest.raises(ValueError, match="SCHEDULE_MEAN_COST_NOT_EXACT"):
        thompson_sampling_schedule(("a",), {"a": {"successes": 1, "failures": 1, "mean_cost_usd": 0.1}})
    with pytest.raises(ValueError, match="SCHEDULE_MEAN_COST_NONPOSITIVE"):
        thompson_sampling_schedule(("a",), {"a": {"successes": 1, "failures": 1, "mean_cost_usd": "0"}})


def test_s6_operad_yield_per_dollar_and_retirement_audit():
    assert operad_yield_per_dollar(4, Decimal("0.02")) == Decimal("200")
    assert operad_yield_per_dollar(4, Decimal("0")) == Decimal("0")

    with pytest.raises(ValueError, match="OPERAD_YIELD_COUNTS_INVALID"):
        operad_yield_per_dollar(True, Decimal("0.01"))

    active, retired = operad_retirement_audit(
        [
            {"operad_id": "op_useful", "eval_runs": 5, "yield_per_dollar": Decimal("120")},
            {"operad_id": "op_unused", "eval_runs": 4, "yield_per_dollar": Decimal("0")},
            {"operad_id": "op_new", "eval_runs": 1, "yield_per_dollar": Decimal("0")},
        ],
        min_evaluation_runs=3,
    )
    assert active == ["op_useful", "op_new"]
    assert retired == ["op_unused"]
