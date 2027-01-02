"""Seat measurement honesty (W-12, W-14). AuthorityEffect: None."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_woland.entrypoints import calibration_cli
from omega_engine_woland.infrastructure.teamwork_retinue import load_retinue_plan
from omega_engine_woland.tests.test_teamwork import reply, start_teamwork
from omega_engine_woland.use_cases.teamwork import TeamworkRun, drive_teamwork
from omega_engine_woland.use_cases.teamwork_reports import seat_credit

CAMPAIGN = Path(__file__).resolve().parents[2] / "_ic/darpa/woland/calibration/opus55_fable51_campaign_01"
TASK = {"kind": "task"}


def _counts(run):
    c = run.retinue_coverage
    return c["contributed"], c["distinct_workers"], c["distinct_models"], c["undeclared_model_contributions"]


def test_one_session_contributing_every_seat_is_one_worker():
    run = drive_teamwork(start_teamwork("Write hello", run_id="w12", retinue_plan=load_retinue_plan()), reply)
    contributed, workers, models, undeclared = _counts(run)
    assert (contributed, workers, models) == (22, 1, 0)
    assert undeclared == run.retinue_coverage["model_contributions"]


def test_two_workers_are_counted_as_two():
    def two(action, **kw):
        return reply(action, worker="host-b" if action.role_id == "koroviev" else "host-a", **kw)
    run = drive_teamwork(start_teamwork("Write hello", run_id="w12b", retinue_plan=load_retinue_plan()), two)
    assert _counts(run)[1] == 2


def _entry(role, finding, *, communication="pfp", scope=TASK, candidate="c1", action="a1"):
    return {"role_id": role, "worker": "w", "model": "m", "communication": communication,
            "finding": finding, "claim_sha256": hashlib.sha256(finding.encode("utf-8")).hexdigest(),
            "scope": scope, "candidate_sha256": candidate,
            "source_action_id": action, "repair_attempts": []}


def test_seat_credit_counts_model_findings_once_and_never_process_codes():
    dispositions = {"entries": [
        _entry("azazello", "missing bounds check"),
        _entry("azazello", "missing bounds check", action="a2"),          # same seat, scope, candidate, claim: once
        _entry("azazello", "unchecked division"),                         # same scope and candidate, another claim: counted
        _entry("koroviev", "missing bounds check"),                       # another seat: its own credit
        _entry("koroviev", "digestion.blocked[0]:residual:HOST_ARTIFACTS_REQUIRED"),
        _entry("hella", "syntax ok", communication="deterministic"),
        _entry("", "host gate failed", communication="host"),
    ]}
    report = seat_credit(TeamworkRun(run_id="w14", objective="w14", max_actions=32), dispositions)
    assert report["schema_version"] == "omega.woland.seat-credit.v3"
    assert {seat: row["findings"] for seat, row in report["seats"].items()} == {"azazello": 2, "koroviev": 1}
    assert report["excluded"] == {"non_model_seat": 2, "process_code": 1, "duplicate_finding": 1}
    assert "w" not in report["seats"]


def test_legacy_string_findings_on_the_whole_task_keep_their_claim_identity():
    # Review of 6ed9208be, P2b: every legacy string is lifted to whole-task scope, so scope alone would merge them.
    entries = [_entry("azazello", text, action=f"a{i}") for i, text in
               enumerate(["missing bounds check", "unchecked division", "missing bounds check"])]
    report = seat_credit(TeamworkRun(run_id="w14b", objective="w14b", max_actions=32), {"entries": entries})
    assert (report["seats"]["azazello"]["findings"], report["excluded"]["duplicate_finding"]) == (2, 1)


def test_leave_one_out_requires_a_floor(capsys):
    with pytest.raises(SystemExit) as exit_info:
        calibration_cli.main(["seat-value", "--campaign", str(CAMPAIGN), "--leave-one-out"])
    assert exit_info.value.code == 2
    assert "--min-settled-runs" in capsys.readouterr().err


def test_saved_campaign_has_no_settled_run_so_every_seat_is_insufficient(capsys):
    assert calibration_cli.main(["seat-value", "--campaign", str(CAMPAIGN),
                                 "--leave-one-out", "--min-settled-runs", "1"]) == 0
    report = json.loads(capsys.readouterr().out)
    marginal = report["leave_one_out"]
    assert marginal["counterfactual"] == "ACCOUNTING_ONLY"
    assert len(report["runs"]) + len(report["refused_runs"]) == report["woland_records_with_state"]
    assert {row["status"] for row in marginal["seats"]} == {"INSUFFICIENT_EVIDENCE"}
    assert {row["settled_runs"] for row in marginal["seats"]} == {0}
    assert sum(row["open_raised"] for row in marginal["seats"]) > 0
