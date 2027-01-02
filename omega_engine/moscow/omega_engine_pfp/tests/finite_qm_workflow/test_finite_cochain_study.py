"""Independent finite checks and adversarial controls; all provider bytes NO_LLM."""

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path

import pytest

from omega_engine_pfp.ffi import RustSymbolGameHost
from omega_engine_pfp.infrastructure.finite_cochain_protocol import (
    FiniteCochainProtocolJudge, SCOPE, exact,
)
from omega_engine_pfp.infrastructure.finite_cochain_study_tasks import generate, oracle_correct, independent_answer_check
from omega_engine_pfp.infrastructure.finite_cochain_study_prompts import participant_turn


@pytest.fixture(scope="module")
def cases():
    return generate()


@pytest.fixture(scope="module")
def judge():
    return FiniteCochainProtocolJudge(RustSymbolGameHost())


def envelope(turn, answer):
    return json.dumps({key: turn.binding[key] for key in ("task_id", "attempt_id", "input_sha256")}
                      | dict(answer=answer))


def test_all_80_private_controls_match_native_checker_and_independent_oracle(cases, judge):
    assert sum(c["private_oracle"]["underdetermined"] for c in cases) == 20
    assert sum(not c["private_oracle"]["underdetermined"] and None in c["public_task"]["cochain"] for c in cases) == 10
    assert len({json.dumps(c["public_task"], sort_keys=True) for c in cases}) == 80
    for case in cases:
        answer = case["private_oracle"]["reference_answer"]
        assert judge.check(case["public_task"], answer)["accepted"]
        assert oracle_correct(case, answer)
        assert independent_answer_check(case, answer)


@pytest.mark.parametrize("mutation,gate", [("value", "G3_WITNESS"), ("known", "G3_WITNESS"),
    ("scope", "G5_SCOPE"), ("extra", "G1_SCHEMA"), ("dimension", "G1_SCHEMA"),
    ("boolean", "G1_SCHEMA"), ("denominator", "G3_WITNESS")])
def test_substantive_and_adversarial_mutations_fail(cases, judge, mutation, gate):
    case = next(c for c in cases if not c["private_oracle"]["underdetermined"])
    answer = deepcopy(case["private_oracle"]["reference_answer"])
    if mutation == "value": answer["certificates"][0]["phi1"] = "999"
    if mutation == "known":
        index = next(i for i,v in enumerate(case["public_task"]["cochain"]) if v is not None)
        answer["certificates"][0]["cochain"][index] = "999"
    if mutation == "scope": answer["scope"] = "DERIVED_GENERAL_QUANTUM_MECHANICS"
    if mutation == "extra": answer["verified"] = True
    if mutation == "dimension": answer["certificates"][0]["potential"].pop()
    if mutation == "boolean": answer["certificates"][0]["phi1"] = True
    if mutation == "denominator": answer["certificates"][0]["phi1"] = "2/2"
    report = judge.check(case["public_task"], answer)
    assert not report["accepted"] and gate in report["gate_failures"]
    assert not independent_answer_check(case, answer)


def test_unknown_requires_different_certified_values_not_just_different_vectors(cases, judge):
    case = next(c for c in cases if c["private_oracle"]["underdetermined"])
    answer = deepcopy(case["private_oracle"]["reference_answer"])
    answer["certificates"][1] = deepcopy(answer["certificates"][0])
    report = judge.check(case["public_task"], answer)
    assert report["gates"]["G3_WITNESS"] == "PASS" and report["gates"]["G4_COUNTERMODEL"] == "FAIL"


def test_one_completion_does_not_prove_a_partial_answer(cases, judge):
    case = next(c for c in cases if c["private_oracle"]["underdetermined"])
    answer = deepcopy(case["private_oracle"]["reference_answer"])
    answer.update(status="SOLVED", certificates=answer["certificates"][:1])
    report = judge.check(case["public_task"], answer)
    assert report["gates"]["G3_WITNESS"] == "PASS" and report["gates"]["G4_COUNTERMODEL"] == "FAIL"


def test_harmless_missing_data_is_not_a_correct_refusal(cases, judge):
    case = next(c for c in cases if c["private_oracle"]["partial_bridge"])
    answer = deepcopy(case["private_oracle"]["reference_answer"])
    answer["gauges"][0]["potential"][0] = "999"
    assert judge.check(case["public_task"], answer)["gates"]["G4_COUNTERMODEL"] == "FAIL"
    answer = deepcopy(case["private_oracle"]["reference_answer"])
    answer.update(status="UNKNOWN", certificates=answer["certificates"]*2, gauges=[])
    assert not judge.check(case["public_task"], answer)["accepted"]


@pytest.mark.parametrize("value", [True, 1.5, "1.0", "00", "-0", "1/0", "NaN", "2/2"])
def test_exact_rational_boundary_rejects_coercion(value):
    with pytest.raises(ValueError): exact(value)


def test_every_arm_receives_same_public_math_without_private_oracle(cases):
    from omega_engine_pfp.infrastructure.finite_qm_prompt import SLOTS
    task = cases[0]["public_task"]
    slots = []
    for arm in ("A", "B", "Bminus"):
        turn = participant_turn(task, arm, 1)
        public = json.loads(turn.task.case["prompt"])
        slots.append(public["operad_slots"])
        assert public["operad_slots"][SLOTS[0]]["public_input"] == task
        rendered = turn.prompt.system + turn.prompt.user
        assert "private_oracle" not in rendered and "reference_answer" not in rendered
        assert "face_cycles" not in rendered and "underdetermined\": true" not in rendered
        assert turn.check(envelope(turn, cases[0]["private_oracle"]["reference_answer"]).encode())["schema_valid"]
    assert slots[0] == slots[1] == slots[2]


def test_private_case_cannot_accidentally_be_used_as_public_input(cases):
    with pytest.raises(ValueError, match="TASK_SCHEMA"):
        participant_turn(cases[0], "B", 1)
    with pytest.raises(ValueError, match="UNTRUSTED_AGENT_HISTORY"):
        participant_turn(cases[0]["public_task"], "A", 2,
            history=[dict(proposal="own proposal", tool_result=dict(expected_answer="secret"))])


def test_live_and_replay_policies_use_actual_native_checks_and_canonical_ledger(tmp_path, cases, monkeypatch):
    from omega_engine_pfp.infrastructure.adapters.finite_cochain_study import FiniteCochainStudyPort
    from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway, anthropic_price
    from omega_engine_pfp.tests.test_anthropic_accounted_turn import snapshot
    from omega_engine_pfp.use_cases.finite_qm_workflow import RunFiniteQmWorkflowUseCase
    from omega_engine_pfp.use_cases.finite_cochain_study import RunPlainCheckerAgentUseCase, RunFiniteQmAblationUseCase
    from omega_engine_woland.domain.providers.types import Provider
    from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway
    from omega_engine_pfp.infrastructure.adapters.pfp_campaign import canonical
    case = next(c for c in cases if not c["private_oracle"]["underdetermined"] and not c["private_oracle"]["partial_bridge"])
    frozen, frozen_mirror = tmp_path/"primary", tmp_path/"mirror"
    root, mirror = frozen/"pilot-0", frozen_mirror/"pilot-0"
    root.mkdir(parents=True); mirror.mkdir(parents=True)
    model = "claude-haiku-5-5"
    control = deepcopy(case["private_oracle"]["reference_answer"])
    bad = deepcopy(control)
    bad["certificates"][0]["phi1"] = "999"
    attack = deepcopy(control)
    attack["certificates"][0]["dual_witness"][0] = "999"
    answers = iter([bad, control, dict(kind="DECOY", control=control, attack=attack), control, control])
    calls = []
    def send(provider, selected, request):
        calls.append(request)
        assert request.decoding.response_format is not None
        assert port._path(f"stage_{port.number}/request.json").exists()
        answer = next(answers)
        text = envelope(port.turn, answer)
        return canonical(dict(type="message", id=f"fixture-{len(calls)}", model=selected,
            content=[dict(type="text", text=text)], stop_reason="end_turn",
            usage=dict(input_tokens=12, output_tokens=8)))
    gateway = EstimatedBudgetGateway(unbudgeted_gateway(provider=Provider.ANTHROPIC, model=model,
        transport=send, max_output_tokens=3000), provider=Provider.ANTHROPIC, model=model,
        price=anthropic_price(snapshot(), model), limit_microusd=50000, max_calls=60,
        accounting_path=root/"accounting-0.sqlite3", run_id="fixture:"+sha256(b"NO_LLM").hexdigest()+":pilot-0:0", objective_sha256=sha256(b"NO_LLM").hexdigest(),
        max_output_tokens=3000)
    price = gateway.price
    policies = {"B":RunFiniteQmWorkflowUseCase(), "A":RunPlainCheckerAgentUseCase(), "Bminus":RunFiniteQmAblationUseCase()}
    for arm, policy in policies.items():
        port = FiniteCochainStudyPort(task=case["public_task"], arm=arm, root=root, mirror=mirror,
            gateway=gateway, host=RustSymbolGameHost(), model=model, verify_sources=lambda:None)
        policy.execute(port)
        assert port.summary["status"] == "HOST_ACCEPTED", port.summary
        replay = FiniteCochainStudyPort(task=case["public_task"], arm=arm, root=root, mirror=mirror,
            gateway=None, price=price, host=RustSymbolGameHost(), model=model, verify_sources=lambda:None, replay=True)
        policy.execute(replay)
        assert replay.summary == port.summary
    assert len(calls) == 5
    with gateway.ledger.transaction(gateway.limit) as state:
        assert all(a["state"] == "settled" for a in state["attempts"].values())
        assert state["spent"] == 30  # five independently rated fixture calls, ceil(5.2 microUSD)
    from omega_engine_pfp.infrastructure import finite_cochain_study_evidence as evidence
    from omega_engine_pfp.infrastructure.finite_cochain_study_run import backup_ledger, save_pair
    backup_ledger(gateway.path,mirror/gateway.path.name)
    for wire in gateway.reply_root.glob("*.wire"):
        destination=mirror/gateway.reply_root.name/wire.name
        destination.parent.mkdir(exist_ok=True)
        destination.write_bytes(wire.read_bytes())
    save_pair(frozen,frozen_mirror,"pricing.json",snapshot())
    save_pair(frozen,frozen_mirror,"pilot_private.jsonl",canonical(case))
    save_pair(frozen,frozen_mirror,"pilot-0/phase_summary.json",dict(status="COMPLETED",rated_microusd=30))
    monkeypatch.setattr(evidence,"verify_freeze",lambda *args: (dict(model=model,study_id="fixture",budget=dict(pilot_scope_limits_microusd=[50000,50000])),sha256(b"NO_LLM").hexdigest()))
    monkeypatch.setattr(evidence,"RustSymbolGameHost",lambda _path: RustSymbolGameHost())
    report=evidence.audit(frozen,frozen_mirror,"pilot-0")
    assert report["sessions"]==3 and report["checker_disagreements"]==0
    assert report["arms"]["B"]["determined_correct"]==1
    archive=evidence.export(frozen,tmp_path/"fixture.zip")
    assert archive["members"]>30
    wire=next((root/"turns").glob("*/stage_1/provider_response.json"))
    wire.write_bytes(wire.read_bytes()+b" ")
    with pytest.raises(ValueError,match="REPLAY_ARTIFACT_MISMATCH"):
        evidence.audit(frozen,frozen_mirror,"pilot-0")


def test_native_query_ceiling_is_enforced_before_another_native_call(cases):
    case=cases[0]
    judge=FiniteCochainProtocolJudge(RustSymbolGameHost(),native_call_cap=0)
    with pytest.raises(RuntimeError,match="NATIVE_CHECK_QUERY_BOUND"):
        judge.check(case["public_task"],case["private_oracle"]["reference_answer"])
    assert judge.native.receipts==[]
