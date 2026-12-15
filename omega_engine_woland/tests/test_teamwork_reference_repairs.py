"""Woland reference 2026-11-16 repairs W-01, W-02 and W-03, each with a falsifier.

Every test here fails on the code before its repair (cb9c7241 / main at 34d7f023):

- W-01: an absolute ``scope.path`` passed the reply schema, the validator's reason was
  dropped, and the run stopped on the first such reply.
- W-03: after a build the next action was the first review, not the bound check.
- W-02: reports and the verdict replayed every prefix of the history, once per
  observation, so one call cost a whole trace per observation.
"""

import json
import tempfile

import pytest
from jsonschema import Draft202012Validator

from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run
from omega_engine_woland.tests.teamwork_support import (
    fixture_acceptance,
    fixture_host_observation,
    submit_role,
)
from omega_engine_woland.use_cases.teamwork import next_action, observe
from omega_engine_woland.use_cases.teamwork_pfp import check_teamwork_reply, prepare_teamwork_turn

ABSOLUTE = "/tmp/x/add.py"


@pytest.fixture(autouse=True)
def native_writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, "tempdir", str(tmp_path))


def _run(*, recorded_order=False):
    # The v3 fixture engine: v4 native gates need the native binary and a real checker.
    run = create_teamwork_run("Write add(a, b)", acceptance_check=fixture_acceptance(), historical_v3=True,
                              check_order_policy="check_first_v1")
    assert (run.check_order_policy, run.reply_retry_policy) == ("check_first_v1", "retry_invalid_reply_v1")
    if not recorded_order:
        return run
    # A history recorded before these policies existed replays under its recorded rule.
    from omega_engine_woland.use_cases.teamwork import TeamworkRun

    wire = run.model_dump(mode="json")
    del wire["check_order_policy"], wire["reply_retry_policy"]
    return TeamworkRun.model_validate(wire)


def _wanted(action, kind):
    if kind == "review":  # a model review seat, not the deterministic preflight or intake
        return action.kind == "review" and action.communication == "pfp" and action.phase == "review"
    return action.kind == kind


def _until(run, kind):
    """Drive fixture seats until ``kind`` is pending; host steps pass unless told otherwise."""
    while (action := next_action(run)) is not None and not _wanted(action, kind):
        if action.communication == "host":
            run = observe(run, fixture_host_observation(action))
        else:
            run = submit_role(run, artifacts={"add.py": "1" * 64} if action.kind in ("build", "repair")
                              else None)
    return run


def _envelope(turn, findings):
    return {**{key: turn.binding[key] for key in ("task_id", "attempt_id", "input_sha256")},
            "answer": {"summary": "review", "findings": findings}}


def _reply(action, findings):
    turn = prepare_teamwork_turn(action)
    raw = json.dumps(_envelope(turn, findings)).encode()
    return turn, check_teamwork_reply(action, turn, raw, worker="offline fixture")


def _absolute_finding():
    return [{"claim": "returns a - b", "scope": {"kind": "lines", "path": ABSOLUTE, "start": 1, "end": 1}}]


def test_new_runs_bind_the_reply_rule_and_the_check_first_order_is_opt_in():
    # The check-first order is opt-in until the older walk-through tests move to it.
    run = create_teamwork_run("Write add(a, b)", acceptance_check=fixture_acceptance(), historical_v3=True)
    assert (run.check_order_policy, run.reply_retry_policy) == (None, "retry_invalid_reply_v1")


# W-01 -----------------------------------------------------------------------------


def test_the_reply_schema_refuses_an_absolute_path_before_the_validator_does():
    run = _until(_run(), "review")
    turn, _observed = _reply(next_action(run), [])
    validator = Draft202012Validator(turn.prompt.response_schema)
    relative = [{**_absolute_finding()[0], "scope": {"kind": "lines", "path": "src/add.py", "start": 1,
                                                     "end": 1}}]
    assert validator.is_valid(_envelope(turn, relative))
    assert not validator.is_valid(_envelope(turn, _absolute_finding()))


@pytest.mark.parametrize("path", ["/abs.py", "a\\b.py", "C:/x.py", "a//b.py", "./a.py", "a/../b.py",
                                  "..", ".", "a/", " a.py"])
def test_the_schema_path_rule_refuses_what_the_validator_refuses(path):
    import re

    from omega_engine_woland.use_cases.teamwork.finding import PATH_PATTERN, ScopeFile

    assert re.match(PATH_PATTERN, path) is None
    with pytest.raises(ValueError):
        ScopeFile(kind="file", path=path)


@pytest.mark.parametrize("path", ["a.py", "src/app.py", ".github/x.yml", "a/.b", "..."])
def test_the_schema_path_rule_admits_what_the_validator_admits(path):
    import re

    from omega_engine_woland.use_cases.teamwork.finding import PATH_PATTERN, ScopeFile

    assert re.match(PATH_PATTERN, path) is not None
    assert ScopeFile(kind="file", path=path).path == path


def _backwards_finding():
    # Admitted by the schema (it states no order between lines); refused by the validator.
    return [{"claim": "returns a - b", "scope": {"kind": "lines", "path": "add.py", "start": 3, "end": 1}}]


def test_an_invalid_finding_keeps_the_validators_reason():
    run = _until(_run(), "review")
    _turn, observed = _reply(next_action(run), _backwards_finding())
    assert observed.blocked and observed.metadata["failure_code"] == "FINDING_INVALID"
    assert "start after end" in observed.metadata["failure_detail"]
    assert "start after end" in observed.summary


def test_an_absolute_path_is_now_refused_by_the_schema_it_was_shown():
    run = _until(_run(), "review")
    _turn, observed = _reply(next_action(run), _absolute_finding())
    assert observed.blocked and observed.metadata["failure_code"] == "MALFORMED_REVIEW"


def test_an_invalid_review_reply_asks_the_same_seat_again_then_stops_after_four_attempts():
    run = _until(_run(), "review")
    seat = next_action(run)
    seen = {seat.action_id}
    for _attempt in range(3):
        _turn, observed = _reply(next_action(run), _absolute_finding())
        run = observe(run, observed)
        again = next_action(run)
        assert run.work_status != "blocked"
        assert (again.kind, again.role_id) == ("review", seat.role_id)
        assert again.action_id not in seen
        seen.add(again.action_id)
    _turn, observed = _reply(next_action(run), _absolute_finding())
    run = observe(run, observed)
    assert run.work_status == "blocked"
    assert next_action(run).role_id != seat.role_id


def test_a_retried_seat_continues_the_lap_once_its_reply_is_valid():
    run = _until(_run(), "review")
    seat = next_action(run).role_id
    run = observe(run, _reply(next_action(run), _absolute_finding())[1])
    run = observe(run, _reply(next_action(run), [])[1])
    after = next_action(run)
    assert after.role_id != seat and run.work_status != "blocked"


def test_historical_runs_keep_stopping_on_an_invalid_reply():
    run = _until(_run(recorded_order=True), "review")
    run = observe(run, _reply(next_action(run), _absolute_finding())[1])
    assert run.work_status == "blocked"


def test_the_remote_executor_retries_an_invalid_finding():
    from omega_engine_woland.tests.test_teamwork_openrouter import (
        Gateway,
        OfflineFixtureOpenRouterTeamworkExecutor,
        action,
    )

    gateway = Gateway(json.dumps({"summary": "s", "findings": _backwards_finding()}))
    observed = OfflineFixtureOpenRouterTeamworkExecutor(gateway, "vendor/model",
                                                        max_reply_repairs=1)(action("review"))
    assert observed.blocked and observed.metadata["failure_code"] == "FINDING_INVALID"
    assert len(gateway.calls) == 2 and observed.metadata["pfp_attempt"] == 1


# W-03 -----------------------------------------------------------------------------


def test_a_build_is_checked_before_any_review():
    run = _until(_run(), "build")
    run = submit_role(run, artifacts={"add.py": "2" * 64})
    assert next_action(run).kind == "recheck"


def test_a_failed_check_goes_to_repair_without_a_review():
    run = _until(_run(), "build")
    run = submit_role(run, artifacts={"add.py": "2" * 64})
    run = observe(run, fixture_host_observation(next_action(run), findings=("add returns a - b",)))
    repair = next_action(run)
    assert repair.kind == "repair"
    assert not any(item.metadata.get("role_id") == "koroviev" for item in run.observations)
    assert "add returns a - b" in repair.findings


def test_a_passed_check_reviews_then_finishes_without_checking_the_same_bytes_twice():
    run = _until(_run(), "build")
    run = submit_role(run, artifacts={"add.py": "2" * 64})
    run = observe(run, fixture_host_observation(next_action(run)))
    assert next_action(run).kind == "review"
    run = _until(run, "ddc_store")
    rechecks = [item for item in run.observations if item.metadata.get("role_id") == "host_acceptance"]
    assert len(rechecks) == 1 and run.observations.index(rechecks[0]) == 6
    from omega_engine_woland.use_cases.teamwork.verdict import checker_verdict
    from omega_engine_woland.use_cases.teamwork import _course

    assert checker_verdict(run, _course(run)[1])["verdict"] == "CHECK_PASSED"


def test_historical_runs_keep_reviewing_before_the_check():
    run = _until(_run(recorded_order=True), "build")
    run = submit_role(run, artifacts={"add.py": "2" * 64})
    assert next_action(run).kind == "review"


# W-02 -----------------------------------------------------------------------------


def _repaired_run():
    """A run with a failed check, a repair, a passed check and a full review lap."""
    run = _until(_run(), "build")
    run = submit_role(run, artifacts={"add.py": "2" * 64})
    run = observe(run, fixture_host_observation(next_action(run), findings=("add returns a - b",)))
    run = submit_role(run, artifacts={"add.py": "3" * 64})
    return _until(run, "ddc_store")


def test_one_replay_yields_the_action_of_every_prefix():
    from omega_engine_woland.use_cases.teamwork.actions import replayed_actions
    from omega_engine_woland.use_cases.teamwork.legacy import _observation_prefix

    run = _repaired_run()
    replayed = replayed_actions(run)
    assert len(replayed) == len(run.observations) > 20
    for index, action in enumerate(replayed):
        expected = next_action(_observation_prefix(run, index))
        assert action == expected
        assert action.action_id == run.observations[index].action_id


def test_the_verdict_and_dispositions_replay_the_history_once(monkeypatch):
    from omega_engine_woland.use_cases import teamwork_reports
    from omega_engine_woland.use_cases.teamwork import _course, actions, trace_v3
    from omega_engine_woland.use_cases.teamwork.verdict import checker_verdict

    run = _repaired_run()
    calls = []
    original = trace_v3._trace_v3

    def counted(*args, **kwargs):
        calls.append(len(args[0].observations))
        return original(*args, **kwargs)

    monkeypatch.setattr(actions, "_trace_v3", counted)
    calls.clear()
    assert checker_verdict(run, _course(run)[1])["verdict"] == "CHECK_PASSED"
    verdict_calls = list(calls)
    calls.clear()
    teamwork_reports.finding_dispositions(run)
    disposition_replays = [count for count in calls if count < len(run.observations)]
    # Before W-02 each checked or blocked observation (verdict) and every observation
    # (dispositions) cost one prefix replay; now neither replays a prefix at all.
    assert [count for count in verdict_calls if count < len(run.observations)] == []
    assert disposition_replays == []
