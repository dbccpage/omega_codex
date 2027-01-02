"""Dissent survives repair and clean reviews without becoming verified truth."""

import copy
import hashlib

import pytest

from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import (
    advance_until,
    fixture_acceptance,
    fixture_host_observation,
    submit_role,
)
from omega_engine_woland.use_cases.teamwork import TeamworkRun, next_action, observe
from omega_engine_woland.use_cases.teamwork_reports import finding_dispositions, seat_credit


def _reviewed_candidate(*, max_repairs=1):
    run = advance_until(create_teamwork_run("Repair a meaningful artifact", historical_v3=True, max_repairs=max_repairs,
                        acceptance_check=fixture_acceptance()),
                        kind="build")
    run = submit_role(run, content="Original finite candidate", artifacts={"pure-fixture": "f" * 64})
    source_action = next_action(run)
    run = submit_role(run, findings=("The boundary case is incorrect",))
    while (action := next_action(run)) is not None and action.kind == "review":
        run = submit_role(run)
    return run, source_action


def test_open_dissent_binds_original_role_action_and_candidate():
    run, action = _reviewed_candidate(max_repairs=0)
    report = finding_dispositions(run)
    assert run.work_status == "partial"
    assert report["open_findings"] == ["The boundary case is incorrect"]
    assert len(report["entries"]) == 1
    entry = report["entries"][0]
    assert entry["source_action_id"] == action.action_id
    assert entry["role_id"] == "koroviev"
    assert entry["candidate_sha256"] == hashlib.sha256(b"Original finite candidate").hexdigest()
    assert entry["disposition"] == "OPEN"
    assert entry["repair_attempts"] == []
    assert entry["resolution_verified"] is False


def test_later_observed_repair_retains_dissent_without_certifying_resolution():
    run, original = _reviewed_candidate()
    repair = next_action(run)
    assert repair.kind == "repair"
    run = submit_role(run, content="Changed finite candidate", artifacts={"pure-fixture": "e" * 64})
    while next_action(run) is not None:
        if next_action(run).communication == "host":
            run = observe(run, fixture_host_observation(next_action(run)))
        else:
            run = submit_role(run)
    entry = finding_dispositions(run)["entries"][0]
    assert run.work_status == "completed"
    assert entry["source_action_id"] == original.action_id
    assert entry["disposition"] == "CARRIED_TO_REPAIR"
    assert entry["repair_attempts"] == [{"action_id": repair.action_id, "kind": "repair",
        "worker": "offline fixture host", "blocked": False,
        "result_candidate_sha256": hashlib.sha256(b"Changed finite candidate").hexdigest(),
        "result_artifacts": {"pure-fixture": "e" * 64}}]
    assert entry["resolution_verified"] is False
    # The bound host check passed on the final bytes, so it decides (verdict.py).
    assert run.evidence_verdict == "CHECK_PASSED"
    # Only the repair was checked: an association, not a confirmation of the finding.
    credit = seat_credit(run)
    assert credit["seats"]["koroviev"] == {"findings": 1, "FAIL_THEN_PASS_WITH_REPAIR": 0,
        "PASS_WITH_REPAIR": 1, "NO_CHECK_ASSOCIATION": 0}


def test_blocked_repair_is_an_observed_attempt_and_the_finding_stays_open():
    run, _action = _reviewed_candidate()
    repair = next_action(run)
    run = submit_role(run, blocked=True)
    entry = finding_dispositions(run)["entries"][0]
    assert entry["disposition"] == "OPEN"
    assert entry["repair_attempts"][0]["action_id"] == repair.action_id
    assert entry["repair_attempts"][0]["blocked"] is True
    assert entry["resolution_verified"] is False


def test_history_tampering_cannot_be_hidden_by_a_derived_disposition():
    run, _action = _reviewed_candidate()
    wire = copy.deepcopy(run.model_dump(mode="json"))
    wire["observations"][6]["findings"] = []
    with pytest.raises(ValueError):
        finding_dispositions(TeamworkRun.model_validate(wire))


def test_legacy_history_is_not_backdated_into_governed_dissent_evidence():
    report = finding_dispositions(TeamworkRun(run_id="historical", objective="Retained historical task"))
    assert report["status"] == "LEGACY_UNMEASURED"
    assert report["entries"] == []
    assert report["authority_effect"] == "None"
