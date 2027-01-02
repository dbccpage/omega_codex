"""Typed, scoped teamwork findings (Woland review F11) at the reply boundary."""

import hashlib
import json
import tempfile
from pathlib import Path

import pytest
from pydantic import ValidationError

from omega_engine_woland.use_cases.teamwork import TeamworkObservation
from omega_engine_woland.use_cases.teamwork.finding import (
    SCOPE_ADAPTER,
    ScopeLines,
    ScopeTask,
    TeamworkFinding,
    lift_legacy,
    meets,
    reopened_seats,
    within,
)

CASES = json.loads((Path(__file__).resolve().parents[1] / "config"
                    / "teamwork_finding_scope_cases_v1.json").read_text(encoding="utf-8"))


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def scope(value):
    return SCOPE_ADAPTER.validate_python(value)


@pytest.mark.parametrize("row", CASES["order"], ids=lambda row: json.dumps([row["a"], row["b"]]))
def test_order_and_meet_match_the_shared_cases(row):
    a, b = scope(row["a"]), scope(row["b"])
    assert within(a, b) is row["a_within_b"]
    assert within(b, a) is row["b_within_a"]
    assert meets(a, b) is row["meet"] and meets(b, a) is row["meet"]


@pytest.mark.parametrize("value", CASES["invalid_scopes"], ids=json.dumps)
def test_unsupported_scopes_are_refused(value):
    with pytest.raises(ValidationError):
        scope(value)
    with pytest.raises(ValidationError):
        TeamworkFinding.model_validate({"claim": "c", "scope": value})


@pytest.mark.parametrize("value", CASES["invalid_findings"], ids=json.dumps)
def test_unsupported_findings_are_refused(value):
    with pytest.raises(ValidationError):
        TeamworkFinding.model_validate(value)


def test_a_string_finding_lifts_to_the_whole_task():
    for row in CASES["legacy_lift"]:
        assert lift_legacy(row["text"]).model_dump(mode="json") == row["finding"]
        assert TeamworkFinding.model_validate(row["finding"]) == lift_legacy(row["text"])


@pytest.mark.parametrize("row", CASES["reopen"], ids=lambda row: json.dumps(row["repair"]))
def test_a_repair_reopens_only_the_seats_whose_findings_it_meets(row):
    pairs = [(item["seat"], scope(item["scope"])) for item in row["findings"]]
    assert reopened_seats(pairs, [scope(item) for item in row["repair"]]) == set(row["reopened"])


def _review_reply(findings):
    from omega_engine_woland.tests.test_teamwork_openrouter import action
    from omega_engine_woland.use_cases.teamwork_pfp import (
        check_teamwork_reply,
        prepare_teamwork_turn,
    )

    pending = action(kind="review")
    turn = prepare_teamwork_turn(pending)
    raw = json.dumps({**{key: turn.binding[key] for key in ("task_id", "attempt_id", "input_sha256")},
                      "answer": {"summary": "Concrete review", "findings": findings}}).encode()
    return pending, check_teamwork_reply(pending, turn, raw, worker="offline fixture")


LINES = {"kind": "lines", "path": "solution.py", "start": 1, "end": 2}


def test_a_review_reply_keeps_a_typed_scoped_finding():
    # On main the reply schema allowed only strings, so this reply was refused as
    # MALFORMED_REVIEW and the scope was lost.
    _, observed = _review_reply([
        {"claim": "missing return", "scope": LINES, "evidence_ref": "solution.py:1"},
        "names are unclear"])
    assert not observed.blocked
    assert observed.findings == ("missing return", "names are unclear")
    first, second = observed.finding_records
    assert first.scope == ScopeLines(**LINES) and first.evidence_ref == "solution.py:1"
    assert second == lift_legacy("names are unclear") and second.scope == ScopeTask(kind="task")
    wire = observed.model_dump(mode="json")
    assert wire["finding_records"][0]["scope"] == LINES
    assert TeamworkObservation.model_validate(wire).finding_records == observed.finding_records


def test_a_string_only_review_reply_keeps_its_bytes():
    _, observed = _review_reply(["missing return"])
    assert not observed.blocked and observed.finding_records == ()
    assert "finding_records" not in observed.model_dump(mode="json")
    assert observed.typed_findings == (lift_legacy("missing return"),)


@pytest.mark.parametrize("item,code", [
    ({"claim": "missing return", "scope": {**LINES, "start": 3}}, "FINDING_INVALID"),
    # W-01: a new run's reply schema states the path rule, so the schema refuses this first.
    ({"claim": "missing return", "scope": {"kind": "file", "path": "../outside.py"}}, "MALFORMED_REVIEW"),
    ({"claim": "missing return", "scope": LINES, "seat": "woland"}, "MALFORMED_REVIEW"),
    ({"claim": "missing return", "scope": {"kind": "repository"}}, "MALFORMED_REVIEW"),
])
def test_an_unsupported_typed_finding_blocks_the_reply(item, code):
    _, observed = _review_reply([item])
    assert observed.blocked and observed.metadata["failure_code"] == code
    assert observed.findings == () and observed.finding_records == ()


def test_records_must_be_the_findings():
    record = TeamworkFinding(claim="missing return", scope=ScopeLines(**LINES))
    with pytest.raises(ValidationError, match="FINDING_RECORDS_MISMATCH"):
        TeamworkObservation(action_id="a", worker="w", summary="s",
                            findings=("other claim",), finding_records=(record,))
    with pytest.raises(ValidationError, match="FINDING_RECORDS_MISMATCH"):
        TeamworkObservation(action_id="a", worker="w", summary="s", finding_records=(record,))


def test_dispositions_and_seat_credit_carry_each_seats_scope():
    # On main a disposition entry had only the finding text, so per-seat credit
    # could not tell which code a finding was about.
    import sys

    from omega_engine_woland.infrastructure.teamwork_intelligence_host import bind_acceptance
    from omega_engine_woland.infrastructure.teamwork_retinue import (
        load_retinue_plan,
        run_hella_check,
    )
    from omega_engine_woland.use_cases.teamwork import next_action, observe, start_teamwork
    from omega_engine_woland.use_cases.teamwork_pfp import (
        check_teamwork_reply,
        prepare_teamwork_turn,
    )
    from omega_engine_woland.use_cases.teamwork_reports import finding_dispositions, seat_credit

    run = start_teamwork("write a function", run_id="typed-finding-fixture", retinue_plan=load_retinue_plan(),
        acceptance_check=bind_acceptance("provider.fixture.v1", (sys.executable, "-c", "raise SystemExit(0)")))
    run = observe(run, run_hella_check(next_action(run)))
    typed = {"claim": "missing return", "scope": LINES}
    while (pending := next_action(run)) is not None and pending.kind != "repair":
        answer = "def broken(): pass" if pending.kind == "build" else {
            "summary": "Concrete fixture role review",
            "findings": [typed, "names are unclear"] if pending.role_id == "koroviev" else []}
        turn = prepare_teamwork_turn(pending)
        raw = json.dumps({**{key: turn.binding[key] for key in (
            "task_id", "attempt_id", "input_sha256")}, "answer": answer}).encode()
        run = observe(run, check_teamwork_reply(pending, turn, raw, worker="offline fixture"))
    assert pending is not None and pending.kind == "repair"
    entries = [entry for entry in finding_dispositions(run)["entries"] if entry["role_id"] == "koroviev"]
    assert [(entry["finding"], entry["scope"]) for entry in entries] == [
        ("missing return", LINES), ("names are unclear", {"kind": "task"})]
    assert all(e["claim_sha256"] == hashlib.sha256(e["finding"].encode("utf-8")).hexdigest()
               for e in finding_dispositions(run)["entries"])
    credit = [entry for entry in seat_credit(run)["entries"] if entry["role_id"] == "koroviev"]
    assert [entry["scope"] for entry in credit] == [LINES, {"kind": "task"}]


def test_replay_refuses_an_edited_scope():
    # Before this check, replay compared only the claims, so a stored record whose
    # scope was edited after the reply was checked passed replay.
    from omega_engine_woland.use_cases.teamwork.finding import ScopeFile
    from omega_engine_woland.use_cases.teamwork_pfp import validate_teamwork_observation

    pending, observed = _review_reply([{"claim": "missing return", "scope": LINES}])
    validate_teamwork_observation(pending, observed)
    edited = observed.model_copy(update={"finding_records": (
        TeamworkFinding(claim="missing return", scope=ScopeFile(kind="file", path="other.py")),)})
    with pytest.raises(ValueError, match="PFP_OBSERVATION_MISMATCH"):
        validate_teamwork_observation(pending, edited)


def test_changed_files_are_the_repair_scope_and_a_bad_path_makes_it_unknown():
    from omega_engine_woland.use_cases.teamwork.finding import ScopeFile, changed_file_scopes

    before = {"a.py": "1", "b.py": "1", "gone.py": "1"}
    after = {"a.py": "2", "b.py": "1", "new.py": "1"}
    assert changed_file_scopes(before, after) == [
        ScopeFile(kind="file", path=path) for path in ("a.py", "gone.py", "new.py")]
    assert changed_file_scopes(before, before) == []
    assert changed_file_scopes(before, {"../x.py": "1"}) == []


def test_adjudication_replays_artifact_and_invocation_bound_cases():
    from omega_engine_woland.use_cases.teamwork.finding import HostTestProbe, ProbeBinding, adjudicate
    data = json.loads((Path(__file__).resolve().parents[1] / "config/teamwork_finding_adjudication_cases_v1.json").read_text(encoding="utf-8"))
    assert len(data["adjudicate"]) == 20
    binding = ProbeBinding.model_validate(data["binding"])
    for row in data["adjudicate"]:
        probes = [HostTestProbe.model_validate(p) for p in row["probes"]]
        assert adjudicate("yeshua", scope(row["scope"]), probes, binding).model_dump(exclude_none=True) == row["expected"]


def test_adjudication_rejects_untrusted_status_and_invalid_probes():
    from omega_engine_woland.use_cases.teamwork.finding import HostTestProbe
    with pytest.raises(ValidationError):
        TeamworkFinding.model_validate({"claim": "x", "scope": {"kind": "task"}, "status": "REFUTED"})
    probe = {"action_id": "p", "test": "t", "outcome": "PASSED", "executed": 1, "exit_status": 0, "artifact_digest": "A", "invocation_digest": "I"}
    for bad in ({**probe, "extra": 1}, {**probe, "outcome": "UNKNOWN"}, {**probe, "executed": -1}, {**probe, "executed": True}, {**probe, "exit_status": 2147483648}):
        with pytest.raises(ValidationError):
            HostTestProbe.model_validate(bad)


def test_adjudication_outcome_grid_and_frontier():
    from omega_engine_woland.use_cases.teamwork.finding import HostTestProbe, ProbeBinding, FindingAdjudication, ScopeTest, adjudicate, frontier
    outcomes = ("PASSED", "FAILED", "SKIPPED", "EXPECTED_FAILURE", "UNEXPECTED_PASS", "COLLECTION_ERROR", "NOT_FOUND", "INTERRUPTED", "INTERNAL_ERROR")
    binding = ProbeBinding(artifact_digest="A", invocation_digest="I")
    test_scope = ScopeTest(kind="test", test="t")
    for outcome in outcomes:
        for exit_status in range(6):
            for executed in range(3):
                probe = HostTestProbe(action_id="p", test="t", outcome=outcome, executed=executed, exit_status=exit_status, artifact_digest="A", invocation_digest="I")
                settled = adjudicate("yeshua", test_scope, [probe], binding).status != "OPEN"
                assert settled == ((outcome, executed, exit_status) in (("PASSED", 1, 0), ("FAILED", 1, 1)))
    records = [("yeshua", test_scope, FindingAdjudication(status="REPRODUCED", probe_action_id="p")),
               ("master", test_scope, FindingAdjudication(status="REFUTED", probe_action_id="p")),
               ("woland", test_scope, FindingAdjudication(status="OPEN", reason="NO_PROBE"))]
    assert [seat for seat, _ in frontier(records)] == ["yeshua", "woland"]
    assert len(records) == 3
    assert reopened_seats(frontier(records), [test_scope]) == {"yeshua", "woland"}
