"""v9 workspace-parity arena: fresh draw, value-free residuals, adaptive thinking.

All provider bytes are NO_LLM fixtures. The native checker is the real host.
"""

from copy import deepcopy
from hashlib import sha256
import json
import random
import re

import pytest

from omega_engine_pfp.ffi import RustSymbolGameHost
from omega_engine_pfp.infrastructure.finite_cochain_protocol import (
    FiniteCochainProtocolJudge, RESIDUAL_PATTERN, residuals, valid_residuals,
)
from omega_engine_pfp.infrastructure.finite_cochain_study_config import STUDIES, study, task_counts
from omega_engine_pfp.infrastructure.finite_cochain_study_prompts import RESIDUAL_ADDENDUM, participant_turn
from omega_engine_pfp.infrastructure.finite_cochain_study_tasks import (
    generate, generate_composed, independent_answer_check, pilots, validate_oracle_case,
)

V9 = study("v9")


@pytest.fixture(scope="module")
def v9_cases():
    main = generate_composed(V9["task_seed"], V9["composition"], V9["task_prefix"])
    calibration = generate_composed(V9["pilot_seed"], V9["calibration_composition"], V9["task_prefix"])
    return main, calibration


@pytest.fixture(scope="module")
def judge():
    return FiniteCochainProtocolJudge(RustSymbolGameHost())


def envelope(turn, answer):
    return json.dumps({key: turn.binding[key] for key in ("task_id", "attempt_id", "input_sha256")}
                      | dict(answer=answer))


def placeholder(answer):
    bad = deepcopy(answer)
    for cert in bad["certificates"]:
        cert["potential"] = ["0"] * len(cert["potential"])
        cert["dual_witness"] = ["0"] * len(cert["dual_witness"])
        cert.update(phi1="0", gamma2="0")
    return bad


def test_manifest_without_version_is_v8_and_v8_draw_is_unchanged():
    assert study() is STUDIES["v8"] and study(None)["thinking"] == "disabled"
    assert study()["max_output_tokens"] == 3000 and study()["feedback"] == "codes"
    # First task of the preserved v8 freeze (study.zip private_oracle.jsonl line 1).
    assert generate()[0]["public_task"]["task_id"] == "fqm8-428ebb534cad3ed697831dd7"
    with pytest.raises(ValueError, match="UNKNOWN_STUDY_VERSION"):
        study("v10")


def test_v9_budget_stays_inside_the_five_dollar_cap_and_matches_the_approved_new_spend():
    allocated = sum(V9["pilot_scope_microusd"]) + V9["main_scope_microusd"] * V9["main_shards"]
    assert allocated == 1350000
    assert V9["prior_reserve_microusd"] + allocated <= V9["total_cap_microusd"]
    assert V9["tasks_per_shard"] * len(STUDIES["v8"]["pilot_arms"]) * 4 <= 60  # scope call cap


def test_v9_draw_is_fresh_disjoint_and_has_the_declared_composition(v9_cases):
    main, calibration = v9_cases
    assert task_counts(V9["composition"]) == (40, 30, 10, 5)
    assert task_counts(V9["calibration_composition"]) == (10, 8, 2, 2)
    assert len(main) == 40 and len(calibration) == 10
    assert sum(c["private_oracle"]["underdetermined"] for c in main) == 10
    assert sum(c["private_oracle"]["partial_bridge"] for c in main) == 5
    assert sum(c["private_oracle"]["underdetermined"] for c in calibration) == 2
    earlier = {c["public_task"]["task_id"] for c in generate() + pilots()}
    ids = [c["public_task"]["task_id"] for c in main + calibration]
    assert len(set(ids)) == 50 and not set(ids) & earlier
    assert all(re.fullmatch(r"fqm9-[0-9a-f]{24}", i) for i in ids)


def test_residuals_are_empty_exactly_when_the_native_checker_accepts(v9_cases, judge):
    """Controls and seven mutation families on all 50 fresh tasks."""
    rng = random.Random(2026110923)
    agree = 0
    for case in v9_cases[0] + v9_cases[1]:
        validate_oracle_case(case)
        task, reference = case["public_task"], case["private_oracle"]["reference_answer"]
        assert judge.check(task, reference)["accepted"] and residuals(task, reference) == ()
        assert independent_answer_check(case, reference)
        for kind in ("potential", "dual", "phi1", "gamma2", "placeholder", "dual_on_vertices", "unknown_one"):
            answer = deepcopy(reference)
            cert = answer["certificates"][0]
            if kind == "potential": cert["potential"][rng.randrange(len(cert["potential"]))] = "999"
            if kind == "dual": cert["dual_witness"][rng.randrange(len(cert["dual_witness"]))] = "1/2"
            if kind == "phi1": cert["phi1"] = "12345"
            if kind == "gamma2": cert["gamma2"] = "7/3"
            if kind == "placeholder": answer = placeholder(answer)
            if kind == "dual_on_vertices": cert["dual_witness"] = cert["dual_witness"][:len(cert["potential"])]
            if kind == "unknown_one": answer.update(status="UNKNOWN", certificates=answer["certificates"][:1], gauges=[])
            tokens = residuals(task, answer)
            assert judge.check(task, answer)["accepted"] == (tokens == ()), (kind, tokens)
            agree += 1
    assert agree == 350


def test_residual_grammar_cannot_carry_a_rational_value(v9_cases):
    task = v9_cases[0][0]["public_task"]
    for forged in ("G3_WITNESS:cert0:phi1:EXPECTED:-3/2", "G3_WITNESS:cert0:phi1:EXPECTED_3_2:1.5",
                   "G3_WITNESS:cert0:phi1:expected 7/3:1", "G3_WITNESS:cert0:phi1:EXPECTED:123"):
        assert re.fullmatch(RESIDUAL_PATTERN, forged) is None
    assert not valid_residuals(["G3_WITNESS:cert0:phi1:EXPECTED:-3/2"])
    answer = placeholder(v9_cases[0][0]["private_oracle"]["reference_answer"])
    tokens = residuals(task, answer)
    assert tokens and valid_residuals(tokens)
    assert all(not set(t) & set("/-. ") for t in tokens)


def test_dimension_error_names_the_field_and_its_public_length(v9_cases):
    case = next(c for c in v9_cases[0] if not c["private_oracle"]["underdetermined"])
    task = case["public_task"]
    answer = deepcopy(case["private_oracle"]["reference_answer"])
    m, n = task["complex"]["c1_dim"], task["complex"]["c0_dim"]
    answer["certificates"][0]["dual_witness"] = ["0"] * n
    assert f"G1_SCHEMA:cert0:dual_witness:LENGTH_EXPECTED:{m}" in residuals(task, answer)


def test_v9_prompts_share_the_residual_definition_and_carry_no_private_data(v9_cases):
    case = v9_cases[0][0]
    task = case["public_task"]
    users = []
    for arm in ("A", "B", "Bminus"):
        turn = participant_turn(task, arm, 1, feedback="residuals")
        rendered = turn.prompt.system + turn.prompt.user
        assert "value-free predicate residual" in rendered and "reference_answer" not in rendered
        assert "private_oracle" not in rendered and "face_cycles" not in rendered
        users.append(json.loads(turn.task.case["prompt"])["operad_slots"])
    assert users[0] == users[1] == users[2]
    # v8 prompts do not gain the addendum.
    assert RESIDUAL_ADDENDUM.strip() not in participant_turn(task, "B", 1).prompt.user


def test_repair_prompt_carries_host_tokens_and_rejects_untrusted_ones(v9_cases):
    case = v9_cases[0][0]
    task = case["public_task"]
    tokens = residuals(task, placeholder(case["private_oracle"]["reference_answer"]))
    turn = participant_turn(task, "B", 2, stage="P3_REPAIR", codes=("G3_WITNESS",),
                            residuals=tokens, feedback="residuals")
    assert "Host predicate residuals" in turn.prompt.user and tokens[0] in turn.prompt.user
    with pytest.raises(ValueError, match="UNTRUSTED_HOST_RESIDUALS"):
        participant_turn(task, "B", 2, stage="P3_REPAIR", codes=("G3_WITNESS",),
                         residuals=("phi1 should be 7/3",), feedback="residuals")
    with pytest.raises(ValueError, match="UNTRUSTED_HOST_RESIDUALS"):
        participant_turn(task, "B", 2, stage="P3_REPAIR", codes=("G3_WITNESS",), residuals=tokens)
    with pytest.raises(ValueError, match="UNTRUSTED_AGENT_HISTORY"):
        participant_turn(task, "A", 2, feedback="residuals", history=[dict(
            proposal="p", tool_result=["G3_WITNESS"], residuals=["G3_WITNESS:cert0:phi1:EXPECTED:-3/2"])])


def test_calibration_gates_are_ordered_and_integer():
    from omega_engine_pfp.infrastructure.finite_cochain_study_evidence import calibration_outcome
    projection = dict(fixed_calls_per_task=6, calibration_tasks=10, main_tasks=40, ceiling_microusd=600000)
    assert calibration_outcome(7, 9, 1, 10, projection, V9)[0] == "NOT_ADMITTED_MECHANICS"
    assert calibration_outcome(10, 1, 1, 10, projection, V9)[0] == "FLOOR_PERSISTS"
    # 20 calls at 2,000 microUSD: 2000 * (6 + 2) * 40 = 640,000 > 600,000.
    assert calibration_outcome(10, 2, 40000, 20, projection, V9)[0] == "BUDGET_PROJECTION_EXCEEDED"
    outcome, numerator, denominator = calibration_outcome(10, 2, 30000, 20, projection, V9)
    assert outcome == "CALIBRATION_PASSED_MECHANICS_FLOOR_AND_PROJECTION"
    assert numerator == 30000 * (60 + 20) * 40 and denominator == 200
    assert calibration_outcome(10, 2, 0, 0, projection, V9)[0] == "BUDGET_PROJECTION_EXCEEDED"


def test_v9_port_live_and_replay_send_adaptive_thinking_and_feed_residuals(tmp_path, v9_cases):
    from omega_engine_pfp.infrastructure.adapters.finite_cochain_study import FiniteCochainStudyPort
    from omega_engine_pfp.infrastructure.adapters.pfp_campaign import canonical
    from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway, anthropic_price
    from omega_engine_pfp.tests.test_anthropic_accounted_turn import snapshot
    from omega_engine_pfp.use_cases.finite_qm_workflow import RunFiniteQmWorkflowUseCase
    from omega_engine_pfp.use_cases.finite_cochain_study import RunPlainCheckerAgentUseCase, RunFiniteQmAblationUseCase
    from omega_engine_woland.domain.providers.types import Provider
    from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway
    case = next(c for c in v9_cases[1] if not c["private_oracle"]["underdetermined"]
                and not c["private_oracle"]["partial_bridge"])
    root, mirror = tmp_path/"primary"/"pilot-0", tmp_path/"mirror"/"pilot-0"
    root.mkdir(parents=True); mirror.mkdir(parents=True)
    model = "claude-haiku-5-5"
    control = deepcopy(case["private_oracle"]["reference_answer"])
    bad = placeholder(control)
    attack = deepcopy(control)
    attack["certificates"][0]["dual_witness"][0] = "999"
    answers = iter([bad, control, bad, control, dict(kind="DECOY", control=control, attack=attack), bad, control])
    calls = []
    def send(provider, selected, request):
        calls.append(request)
        answer = next(answers)
        return canonical(dict(type="message", id=f"fixture-{len(calls)}", model=selected,
            content=[dict(type="thinking", thinking="", signature="fixture"), dict(type="text", text=envelope(port.turn, answer))],
            stop_reason="end_turn", usage=dict(input_tokens=12, output_tokens=40,
                output_tokens_details=dict(thinking_tokens=32))))
    gateway = EstimatedBudgetGateway(unbudgeted_gateway(provider=Provider.ANTHROPIC, model=model,
        transport=send, max_output_tokens=8000), provider=Provider.ANTHROPIC, model=model,
        price=anthropic_price(snapshot(), model), limit_microusd=200000, max_calls=60,
        accounting_path=root/"accounting-0.sqlite3", run_id="fixture:"+sha256(b"NO_LLM").hexdigest()+":pilot-0:0",
        objective_sha256=sha256(b"NO_LLM").hexdigest(), max_output_tokens=8000)
    policies = {"A": RunPlainCheckerAgentUseCase(), "B": RunFiniteQmWorkflowUseCase(), "Bminus": RunFiniteQmAblationUseCase()}
    for arm, policy in policies.items():
        port = FiniteCochainStudyPort(task=case["public_task"], arm=arm, root=root, mirror=mirror,
            gateway=gateway, host=RustSymbolGameHost(), model=model, verify_sources=lambda: None, study=V9)
        policy.execute(port)
        assert port.summary["status"] == "HOST_ACCEPTED", port.summary
        prefix = root/port.prefix
        first = json.loads((prefix/"stage_1/request.json").read_bytes())
        assert first["thinking"] == {"type": "adaptive"} and first["output_config"]["effort"] == "medium"
        assert first["max_tokens"] == 8000
        latency = json.loads((prefix/"stage_1/latency.json").read_bytes())
        assert set(latency) == {"nanoseconds"} and type(latency["nanoseconds"]) is int
        receipt = json.loads((prefix/"stage_1/receipt.json").read_bytes())["result"]
        assert receipt["host_residuals"] and valid_residuals(receipt["host_residuals"])
        second = (prefix/"stage_2/request.json").read_text()
        assert receipt["host_residuals"][0] in second
        accepted = json.loads((prefix/"stage_2/receipt.json").read_bytes())["result"]
        assert accepted["host_residuals"] == []
        replay = FiniteCochainStudyPort(task=case["public_task"], arm=arm, root=root, mirror=mirror,
            gateway=None, price=gateway.price, host=RustSymbolGameHost(), model=model,
            verify_sources=lambda: None, replay=True, study=V9)
        policy.execute(replay)
        assert replay.summary == port.summary
    assert len(calls) == 7


def test_v8_port_still_sends_disabled_thinking_and_float_free_v9_only(v9_cases):
    from omega_engine_pfp.infrastructure.adapters.finite_cochain_study import FiniteCochainStudyPort
    case = generate()[0]
    port = FiniteCochainStudyPort(task=case["public_task"], arm="B", root="unused", mirror="unused",
        gateway=None, host=RustSymbolGameHost(), model="claude-haiku-5-5", verify_sources=lambda: None,
        replay=True, price=object())
    assert port.study["thinking"] == "disabled" and port.max_output_tokens == 3000
    with pytest.raises(ValueError, match="UNSAFE_TASK_ID"):
        FiniteCochainStudyPort(task=v9_cases[0][0]["public_task"], arm="B", root="unused", mirror="unused",
            gateway=None, host=RustSymbolGameHost(), model="claude-haiku-5-5", verify_sources=lambda: None,
            replay=True, price=object())
