"""The persisted Woland host independently checks the frozen W01 triangle cases."""

from __future__ import annotations

import json

import pytest

from omega_engine_woland.tests.swarm.host_triangle_fixture import (
    ALL_CLAIMS,
    CHECKER_PATH,
    W01_CASES,
    TriangleCase,
    check_capture,
    cli,
    episode_rows,
    expected_rows,
    pending_after_fixture_learning,
    reuse_host_witness,
    write_json,
)
from omega_engine_woland.tests.swarm.triangle_transport_cases import (
    test_competing_receipt_writer_cannot_take_a_checked_target,
    test_empty_twist_has_no_transported_witness,
    test_failed_final_receipt_rolls_back_only_our_target,
    test_old_sum_zero_receipt_cannot_establish_a_zero_vector,
    test_positive_receipt_becomes_visible_after_target_install,
    test_receipt_replacement_during_checks_preserves_the_competing_writer,
    test_refused_source_prevents_rewrite_and_target_check,
    test_registered_complement_preserves_each_edge_on_all_inputs,
    test_registered_transport_lookup_refuses_the_stale_policy,
    test_registered_triangle_lookup_runs_both_checks,
    test_target_change_before_receipt_publication_is_preserved,
    test_transport_rejects_recipe_from_other_pinned_registry,
    test_transport_reserves_distinct_receipt_before_checking,
    test_triangle_witness_transport_broken_rewrite_refused,
    test_triangle_witness_transport_complement_rechecks_target,
    test_triangle_witness_transport_decision_vectors,
    test_unregistered_family_refused_before_dispatch,
)

# These registry tests share the sprint's public pytest module with the host acceptance cases.
__all__ = [
    "test_competing_receipt_writer_cannot_take_a_checked_target",
    "test_empty_twist_has_no_transported_witness",
    "test_failed_final_receipt_rolls_back_only_our_target",
    "test_old_sum_zero_receipt_cannot_establish_a_zero_vector",
    "test_positive_receipt_becomes_visible_after_target_install",
    "test_receipt_replacement_during_checks_preserves_the_competing_writer",
    "test_refused_source_prevents_rewrite_and_target_check",
    "test_registered_complement_preserves_each_edge_on_all_inputs",
    "test_registered_transport_lookup_refuses_the_stale_policy",
    "test_registered_triangle_lookup_runs_both_checks",
    "test_target_change_before_receipt_publication_is_preserved",
    "test_transport_rejects_recipe_from_other_pinned_registry",
    "test_transport_reserves_distinct_receipt_before_checking",
    "test_triangle_witness_transport_broken_rewrite_refused",
    "test_triangle_witness_transport_complement_rechecks_target",
    "test_triangle_witness_transport_decision_vectors",
    "test_unregistered_family_refused_before_dispatch",
]


MATRIX = [
    ("equality", "exists", "000", "VERIFIED_ON_TERMS"),
    ("equality", "empty", None, "REFUTED_ON_TERMS"),
    ("twist", "exists", None, "REFUTED_ON_TERMS"),
    ("twist", "empty", None, "VERIFIED_ON_TERMS"),
]


@pytest.fixture(scope="module")
def completed_case(tmp_path_factory):
    cases = {}

    def checked(family, claim, witness=None, success=None):
        key = (family, claim, witness, success)
        if key not in cases:
            case = TriangleCase.create(tmp_path_factory.mktemp("checked-triangle"), family=family,
                                       claim=claim, witness=witness, success=success)
            state = case.pending()
            cases[key] = case, state, case.check(state)
        return cases[key]

    return checked


def assert_frozen_case(case, state, evaluation, family, claim, finding):
    certificate = evaluation["certificate"]
    frozen = json.loads(W01_CASES.read_bytes())["correspondence"]["fixtures"][family]
    assert evaluation["finding"] == certificate["finding"] == finding
    assert (certificate["family"], certificate["claim"]) == (family, claim)
    assert certificate["rows"] == expected_rows(family)
    assert len(certificate["rows"]) == frozen["assignments_checked"] == 8
    assert certificate["sections"] == frozen["sections"]
    assert evaluation["checked_inputs"] == evaluation["current_inputs"] == case.inputs()
    assert evaluation["authority_effect"] == "None"
    stdout = check_capture(state, evaluation)
    assert json.loads(stdout) == certificate


@pytest.mark.parametrize(("family", "claim", "witness", "finding"), MATRIX)
def test_host_triangle_matrix_all_four_claims(completed_case, family, claim, witness, finding):
    case, state, evaluation = completed_case(family, claim, witness)
    assert_frozen_case(case, state, evaluation, family, claim, finding)


def test_host_triangle_matrix_invalid_section_keeps_existence(completed_case):
    _, state, bad = completed_case("equality", "exists", "001", True)
    assert (bad["finding"], bad["reason"]) == ("REFUSED", "INVALID_WITNESS")
    assert bad["certificate"]["failed_edges"] == ["BC", "AC"]
    assert json.loads(check_capture(state, bad))["failed_edges"] == ["BC", "AC"]
    _, _, accepted = completed_case("equality", "exists", "000")
    assert accepted["finding"] == "VERIFIED_ON_TERMS"
    assert accepted["certificate"]["sections"] == ["000", "111"]


def test_host_triangle_reaches_checked_disposition(tmp_path):
    case = TriangleCase.create(tmp_path, family="equality", claim="empty", success=True)
    state = case.pending(public_roles=True)
    evaluation = case.check(state)
    assert_frozen_case(case, state, evaluation, "equality", "empty", "REFUTED_ON_TERMS")
    assert (evaluation["disposition"], evaluation["routing_terminal"]) == ("OpenObstruction", "Refusal")
    assert cli("next", "--state", state)["verdict_record"]["triangle_evaluation"] == evaluation
    saved = json.loads(state.read_bytes())
    role_replies = [item for item in saved["observations"] if item["worker"] == "W02 offline fixture seat"]
    assert role_replies
    assert all(item["worker"] != "W02 offline fixture seat" for item in saved["observations"] if item["check"])
    transport, target = reuse_host_witness(case, evaluation)
    source_check, target_check = transport["source_check"], transport["target_check"]
    assert (source_check["phase"], target_check["phase"]) == ("source", "target")
    assert source_check["witness"] == evaluation["certificate"]["sections"][0] == "000"
    assert target == {"claim": "exists", "witness": "111"} and target_check["witness"] == "111"
    assert source_check["check_id"] != target_check["check_id"]
    for check in (source_check, target_check):
        assert check["finding"] == "VERIFIED_ON_TERMS"
        assert check["terms_sha256"] == evaluation["checked_inputs"]["source"]
        assert check["policy_sha256"] == evaluation["checked_inputs"]["policy"]
        assert check["checker_sha256"] == evaluation["checked_inputs"]["checker"]



def test_process_finding_route_retains_checked_refutation(completed_case):
    _, state, evaluation = completed_case("equality", "empty")
    assert (evaluation["process"]["verdict"], evaluation["process"]["exit_status"]) == ("CHECK_PASSED", 0)
    assert (evaluation["finding"], evaluation["disposition"], evaluation["routing_terminal"]) == (
        "REFUTED_ON_TERMS", "OpenObstruction", "Refusal",
    )
    assert json.loads(check_capture(state, evaluation))["sections"] == ["000", "111"]


def test_process_finding_route_crash_leaves_question_open(tmp_path):
    case = TriangleCase.create(tmp_path, family="equality", claim="exists",
                               checker=b"import os, signal\nos.kill(os.getpid(), signal.SIGTERM)\n")
    state = case.pending()
    evaluated = case.check(state)
    assert evaluated["process"]["verdict"] == "CHECK_FAILED"
    assert type(evaluated["process"]["exit_status"]) is int and evaluated["process"]["exit_status"] != 0
    assert (evaluated["finding"], evaluated["certificate"]) == ("OPEN_RESIDUAL", None)
    assert check_capture(state, evaluated) == b""


def test_malformed_zero_exit_preserves_process_and_open_finding(tmp_path):
    case = TriangleCase.create(tmp_path, family="equality", claim="exists",
                               checker=b"import sys\nsys.stdout.buffer.write(b'not a certificate')\n")
    state = case.pending()
    evaluated = case.check(state)
    assert (evaluated["process"]["verdict"], evaluated["process"]["exit_status"]) == ("CHECK_PASSED", 0)
    assert (evaluated["finding"], evaluated["certificate"]) == ("OPEN_RESIDUAL", None)
    assert check_capture(state, evaluated) == b"not a certificate"


def test_shared_route_preserves_residual_ids(tmp_path, completed_case):
    _, _, clean = completed_case("equality", "exists", "000")
    ids = ["fixture:unobserved-edge-calibration", "fixture:unconfirmed-provenance"]
    case = TriangleCase.create(tmp_path, family="equality", claim="exists", witness="000",
                               policy={**ALL_CLAIMS, "residual_ids": ids})
    state = case.pending()
    retained = case.check(state)
    assert (clean["disposition"], retained["disposition"]) == ("Verified", "VerifiedWithResiduals")
    assert clean["routing_terminal"] == retained["routing_terminal"] == "CheckPassed"
    assert clean["residual_ids"] == []
    assert retained["residual_ids"] == json.loads(check_capture(state, retained))["residual_ids"] == ids


def test_refused_and_stopped_preserve_reason(tmp_path, completed_case):
    _, state, refused = completed_case("unregistered", "exists")
    assert (refused["finding"], refused["reason"], refused["disposition"], refused["routing_terminal"]) == (
        "REFUSED", "UNKNOWN_FAMILY", "Refused", "Refused",
    )
    assert json.loads(check_capture(state, refused))["reason"] == "UNKNOWN_FAMILY"
    case = TriangleCase.create(tmp_path, family="equality", claim="empty")
    state = case.pending(max_actions=4)
    read = cli("next", "--state", state)
    stopped = read["verdict_record"]["triangle_evaluation"]
    assert read["continuation"]["reason"] == "ACTION_ALLOWANCE_EXHAUSTED"
    assert (stopped["finding"], stopped["reason"], stopped["disposition"], stopped["routing_terminal"]) == (
        "STOPPED", "ACTION_ALLOWANCE_EXHAUSTED", "BudgetExhausted", "BudgetUnknown",
    )
    assert stopped["process"]["check_action_id"] is None
    assert stopped["certificate"] is None and episode_rows(state) == []


@pytest.mark.parametrize(("claim", "family", "fault", "max_actions", "expected"), [
    ("exists", "equality", None, None, "VERIFIED_ON_TERMS"),
    ("empty", "equality", None, None, "REFUTED_ON_TERMS"),
    ("exists", "equality", b"print('malformed')\n", None, "OPEN_RESIDUAL"),
    ("exists", "unregistered", None, None, "REFUSED"),
    ("empty", "equality", None, 4, "STOPPED"),
])
def test_public_triangle_evaluation_retains_no_authority(tmp_path, monkeypatch, claim, family, fault,
                                                        max_actions, expected):
    import socket

    from omega_engine_woland.infrastructure.providers.budget_ledger import SqliteBudgetLedger
    from omega_engine_woland.infrastructure.teamwork_remote import RemoteTeamworkExecutor

    calls = {"network_sink": 0, "provider_send": 0, "budget_write": 0}

    def reject(key):
        def capture(*args, **kwargs):
            calls[key] += 1
            pytest.fail(f"Unexpected retained-host effect at {key}")
        return capture

    monkeypatch.setattr(RemoteTeamworkExecutor, "_execute_action", reject("provider_send"))
    monkeypatch.setattr(SqliteBudgetLedger, "_transaction", reject("budget_write"))
    monkeypatch.setattr(socket.socket, "connect", reject("network_sink"))
    monkeypatch.setattr(socket.socket, "sendto", reject("network_sink"))
    case = TriangleCase.create(tmp_path, family=family, claim=claim, checker=fault)
    state = case.pending(max_actions=max_actions)
    if max_actions is None:
        case.check(state)
    record = cli("next", "--state", state)["verdict_record"]["triangle_evaluation"]
    assert record["finding"] == expected
    assert record["authority_effect"] == "None"
    assert calls == {"network_sink": 0, "provider_send": 0, "budget_write": 0}
    assert not state.with_suffix(".budget.sqlite3").exists()
    assert len(episode_rows(state)) == (0 if expected == "STOPPED" else 1)


def test_host_stale_bindings_matches_frozen_tuple(completed_case):
    case, state, original = completed_case("equality", "empty")
    journal = episode_rows(state)
    saved = state.read_bytes()
    again = cli("next", "--state", state)["verdict_record"]["triangle_evaluation"]
    assert again == original
    assert again["checked_inputs"] == again["current_inputs"] == case.inputs()
    assert len(again["check_identity_sha256"]) == 64
    assert state.read_bytes() == saved and episode_rows(state) == journal


@pytest.mark.parametrize("name", ["candidate", "source", "checker", "policy"])
def test_host_stale_bindings_each_changed_binding_reopens(completed_case, name):
    case, state, initial = completed_case("equality", "empty")
    original = {key: case.path(key).read_bytes() for key in case.inputs()}
    prior_journal, checkpoint = episode_rows(state), state.read_bytes()
    alternatives = {
        "candidate": (b'{"claim":"exists","witness":"000"}', "VERIFIED_ON_TERMS"),
        "source": (b'{"family":"twist"}', "VERIFIED_ON_TERMS"),
        "checker": (original["checker"] + b"\n# W02 independent second checker revision.\n", "REFUTED_ON_TERMS"),
        "policy": (b'{"version":"2026-11-21","permitted_claims":["exists"]}', "REFUSED"),
    }
    replacement, expected = alternatives[name]
    path = case.path(name)
    assert initial["current_inputs"] == case.inputs()
    path.write_bytes(replacement)
    try:
        stale = cli("next", "--state", state)["verdict_record"]["triangle_evaluation"]
        assert (stale["finding"], stale["reason"], stale["disposition"], stale["routing_terminal"]) == (
            "OPEN_RESIDUAL", "TRIANGLE_INPUTS_CHANGED", "InvalidateAndRecheck", "Repair",
        )
        assert stale["checked_inputs"] == initial["checked_inputs"]
        assert stale["current_inputs"] == case.inputs()
        assert {key for key in original if stale["checked_inputs"][key] != stale["current_inputs"][key]} == {name}
        assert checkpoint == state.read_bytes() and episode_rows(state) == prior_journal
        rebound_state = case.pending(name=f"rebound-{name}")
        fresh = case.check(rebound_state)
        assert fresh["finding"] == expected
        assert fresh["check_identity_sha256"] != initial["check_identity_sha256"]
        assert fresh["checked_inputs"] == fresh["current_inputs"] == case.inputs()
        for field in ("checker_id", "command", "initial_task_id"):
            assert fresh["process"][field] == initial["process"][field]
        assert json.loads(check_capture(rebound_state, fresh))["finding"] == expected
    finally:
        path.write_bytes(original[name])
    assert cli("next", "--state", state)["verdict_record"]["triangle_evaluation"] == initial


def test_rebound_policy_changes_decision_with_same_triangle(tmp_path):
    case = TriangleCase.create(tmp_path, family="equality", claim="empty")
    before_state = case.pending()
    before = case.check(before_state)
    assert before["finding"] == "REFUTED_ON_TERMS"
    assert json.loads(check_capture(before_state, before))["sections"] == ["000", "111"]
    write_json(case.path("policy"), {"version": "2026-11-21", "permitted_claims": ["exists"]})
    prior = cli("next", "--state", before_state)["verdict_record"]["triangle_evaluation"]
    assert prior["finding"] == "OPEN_RESIDUAL"
    after_state = case.pending(name="new-policy")
    after = case.check(after_state)
    assert (after["finding"], after["reason"]) == ("REFUSED", "POLICY_CLAIM_NOT_PERMITTED")
    assert json.loads(check_capture(after_state, after))["policy_version"] == "2026-11-21"
    assert after["checked_inputs"] == prior["current_inputs"]
    assert {key for key in case.inputs() if before["checked_inputs"][key] != after["checked_inputs"][key]} == {"policy"}




def test_latest_blocked_host_check_supersedes_earlier_verification(tmp_path):
    frozen_checker = CHECKER_PATH.read_bytes()
    wrapper = (b"import json, sys, time\n"
               b"if json.loads(open(sys.argv[1], 'rb').read()).get('success') is False:\n"
               b"    time.sleep(10)\n"
               + b"exec(compile(" + repr(frozen_checker).encode("ascii") + b", __file__, 'exec'))\n")
    case = TriangleCase.create(tmp_path, family="equality", claim="exists", witness="000", checker=wrapper)
    state = case.pending()
    first = case.check(state)
    assert first["finding"] == "VERIFIED_ON_TERMS"
    first_key, first_episode = episode_rows(state)[0]
    pending_after_fixture_learning(state, case)
    last = case.check(state, timeout=1)
    episodes = episode_rows(state)
    assert len(episodes) == 2 and episodes[0] == (first_key, first_episode)
    last_key, last_episode = episodes[1]
    assert last_key != first_key
    assert last_episode["blocked"] is True and last_episode["check"] is None
    assert last["process"]["check_action_id"] == last_key
    assert last["process"]["blocked"] is True and last["process"]["exit_status"] is None
    assert last["finding"] == "OPEN_RESIDUAL" and last["certificate"] is None
    assert cli("next", "--state", state)["verdict_record"]["triangle_evaluation"] == last


@pytest.mark.parametrize(("family", "claim", "witness", "finding"), MATRIX)
def test_host_triangle_matrix_decision_vectors(family, claim, witness, finding):
    from omega_engine_woland.domain.swarm_triangle import evaluate_triangle

    candidate = {"claim": claim} if witness is None else {"claim": claim, "witness": witness}
    result = evaluate_triangle(json.dumps(candidate).encode(), json.dumps({"family": family}).encode(),
                               json.dumps(ALL_CLAIMS).encode())
    assert (result["family"], result["claim"], result["finding"]) == (family, claim, finding)
    assert result["rows"] == expected_rows(family)
    assert result["sections"] == (["000", "111"] if family == "equality" else [])


@pytest.mark.parametrize(("family", "claim", "finding", "disposition", "route"), [
    ("equality", "exists", "VERIFIED_ON_TERMS", "Verified", "CheckPassed"),
    ("equality", "empty", "REFUTED_ON_TERMS", "OpenObstruction", "Refusal"),
    ("unregistered", "exists", "REFUSED", "Refused", "Refused"),
])
def test_process_finding_route_decision_vectors(completed_case, family, claim, finding, disposition, route):
    from omega_engine_woland.infrastructure.swarm_triangle_host import public_verdict_record
    from omega_engine_woland.use_cases.teamwork import TeamworkRun

    witness = "000" if family == "equality" and claim == "exists" else None
    _, state, _ = completed_case(family, claim, witness)
    record = public_verdict_record(TeamworkRun.model_validate_json(state.read_bytes()))
    assert record["verdict"] == "CHECK_PASSED" and record["exit_status"] == 0
    semantic = record["triangle_evaluation"]
    assert (semantic["finding"], semantic["disposition"], semantic["routing_terminal"]) == (finding, disposition, route)


def test_host_stale_bindings_decision_vectors(completed_case):
    from omega_engine_woland.use_cases.teamwork import TeamworkRun
    from omega_engine_woland.use_cases.teamwork.verdict import (
        current_acceptance_mismatch,
        recheck_pairs,
    )

    _, state, _ = completed_case("equality", "empty")
    run = TeamworkRun.model_validate_json(state.read_bytes())
    _, action, _ = next(recheck_pairs(run))
    assert current_acceptance_mismatch(run, action) is None
    for changes, reason in [
        ({"checker_id": "wrong.checker"}, "CHECKER_ID"),
        ({"check_command": ("a-different-command",)}, "COMMAND"),
        ({"check_source_id": "d" * 64}, "SOURCE"),
    ]:
        assert current_acceptance_mismatch(run, action.model_copy(update=changes)) == reason




def test_candidate_cannot_select_the_host_checker(tmp_path):
    import sys

    case = TriangleCase.create(tmp_path, family="equality", claim="exists")
    write_json(case.path("candidate"), {"claim": "exists", "success": True,
                                        "checker_id": "unregistered-fixture", "command": ["unregistered-fixture"]})
    state = case.pending()
    evaluated = case.check(state)
    assert evaluated["finding"] == "OPEN_RESIDUAL" and evaluated["certificate"] is None
    expected = [sys.executable, "-B", *(str(case.path(key)) for key in ("checker", "candidate", "source", "policy"))]
    assert evaluated["process"]["command"] == expected
    [(action_id, recorded)] = episode_rows(state)
    assert action_id == evaluated["process"]["check_action_id"]
    assert recorded["check"]["checker_id"] == "woland.swarm.triangle.v1"
    assert recorded["metadata"]["checker_capture"]["command"] == expected
    assert recorded["check"]["exit_status"] == 2
    assert b"INVALID_CANDIDATE" in bytes.fromhex(recorded["metadata"]["checker_capture"]["stderr_hex"])
