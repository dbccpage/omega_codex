"""Campaign caps hold across arms; each refusal fires on its own violation."""

import json
from decimal import Decimal

import pytest

from omega_engine_woland.entrypoints import calibration_cli
from omega_engine_woland.use_cases.calibration_campaign import (
    ArmRecord,
    CampaignCaps,
    admit_arm,
    answers_match,
    totals,
)

CAPS = CampaignCaps(Decimal("2"), 1_000_000)


def arm(label="a", cost="0.5", tokens=(100_000, 50_000), unknown=0, answer=None):
    return ArmRecord(label=label, kind="woland", model="claude-haiku-5-5", input_tokens=tokens[0],
        output_tokens=tokens[1], rated_cost_usd=Decimal(cost), unknown_cost_attempts=unknown,
        wall_seconds=1.0, provider_calls=3, checker_exit=0, answer=answer)


def test_admission_fits_inside_both_caps():
    assert admit_arm(CAPS, (arm(),), worst_case_cost_usd=Decimal("1.5"), worst_case_tokens=850_000) is None


@pytest.mark.parametrize("cost,tokens,code", [
    ("1.51", 10, "CAMPAIGN_COST_CAP"),
    ("0.01", 850_001, "CAMPAIGN_TOKEN_CAP"),
    ("0", 10, "CAMPAIGN_WORST_CASE_REQUIRED"),
    ("0.01", 0, "CAMPAIGN_WORST_CASE_REQUIRED"),
])
def test_admission_refuses_each_violation(cost, tokens, code):
    assert admit_arm(CAPS, (arm(),), worst_case_cost_usd=Decimal(cost), worst_case_tokens=tokens) == code


def test_unknown_cost_stops_further_arms():
    assert admit_arm(CAPS, (arm(unknown=1),), worst_case_cost_usd=Decimal("0.01"),
        worst_case_tokens=10) == "CAMPAIGN_UNKNOWN_COST_OUTSTANDING"


def test_totals_and_round_trip():
    records = (arm("a"), arm("b", cost="0.25", tokens=(1, 2)))
    spent = totals(records)
    assert spent.cost_usd == Decimal("0.75") and spent.tokens == 150_003
    assert ArmRecord.from_dict(json.loads(json.dumps(records[1].to_dict()))) == records[1]


@pytest.mark.parametrize("bad", [{"rated_cost_usd": Decimal("-1")}, {"input_tokens": True}, {"kind": "other"}])
def test_arm_record_refuses_invalid_fields(bad):
    fields = arm().__dict__ | bad
    with pytest.raises(ValueError):
        ArmRecord(**fields)


def test_answer_comparison_is_exact_including_type():
    assert answers_match({"x": 1, "y": [1]}, {"x": 1, "y": [1]}, ("x", "y"))["match"]
    assert not answers_match({"x": 1}, {"x": True}, ("x",))["match"]
    assert not answers_match({"x": 1}, {"x": 2}, ("x",))["match"]
    assert not answers_match(None, {"x": 1}, ("x",))["match"]


def test_cli_refuses_an_arm_past_the_cap_before_any_provider_or_directory(tmp_path, capsys):
    snapshot = tmp_path / "snapshot.json"
    snapshot.write_text(json.dumps({"rows": [{"id": "m", "pricing": {"prompt": "0.001", "completion": "0.001"}}]}))
    campaign = tmp_path / "campaign"
    assert calibration_cli.main(["init", "--campaign", str(campaign), "--max-cost-usd", "0.01",
        "--max-tokens", "1000", "--pricing-snapshot", str(snapshot)]) == 0
    task = tmp_path / "task"
    task.mkdir()
    (task / "prompt.md").write_text("Compute.", encoding="utf-8")
    (task / "check.py").write_text("raise SystemExit(0)\n", encoding="utf-8")
    capsys.readouterr()
    assert calibration_cli.main(["reference", "--campaign", str(campaign), "--task", str(task),
        "--label", "too-big", "--model", "m"]) == 2
    assert "CAMPAIGN_COST_CAP" in capsys.readouterr().out
    assert not (campaign / "too-big").exists()


def _ledger(arm, attempts, claims, wires):
    import sqlite3

    arm.mkdir(parents=True)
    (arm / "state.budget.sqlite3.replies").mkdir()
    for name, body in wires.items():
        (arm / "state.budget.sqlite3.replies" / name).write_text(json.dumps(body), encoding="utf-8")
    with sqlite3.connect(arm / "state.budget.sqlite3") as db:
        db.execute("create table provider_budget (budget_id text, state text)")
        db.execute("insert into provider_budget values (?, ?)",
                   ("run", json.dumps({"attempts": attempts, "action_claims": claims})))


def test_ledger_usage_charges_in_flight_attempts_and_names_rejected_requests(tmp_path):
    arm = tmp_path / "arm"
    _ledger(arm, {
        "settled": {"state": "settled", "rated_cost_usd": "0.02"},
        "rejected": {"state": "outcome_unknown", "reserved": 90_000},
        "in_flight": {"state": "reserved", "reserved": 100_000, "input_token_estimate": 7000,
                      "max_output_tokens": 3000},
    }, {"settled": {"wire_file": "a.wire"}, "rejected": {"wire_file": "b.wire"}}, {
        "a.wire": {"usage": {"input_tokens": 4000, "output_tokens": 500}},
        "b.wire": {"type": "error", "request_id": "req_1",
                   "error": {"type": "invalid_request_error", "message": "maxItems unsupported"}},
    })
    usage = calibration_cli._woland_usage(arm)
    assert usage["rated_cost_usd"] == Decimal("0.12") and usage["unknown"] == 0
    assert (usage["input_tokens"], usage["output_tokens"], usage["calls"]) == (11_000, 3_500, 3)
    assert usage["request_errors"] == [{"request_id": "req_1", "message": "maxItems unsupported"}]
    assert [item["reserved_microusd"] for item in usage["charged_at_reservation"]] == [100_000]


def test_ledger_usage_keeps_unknown_when_no_bound_is_recorded(tmp_path):
    arm = tmp_path / "arm"
    _ledger(arm, {"lost": {"state": "outcome_unknown"}}, {}, {})
    assert calibration_cli._woland_usage(arm)["unknown"] == 1
