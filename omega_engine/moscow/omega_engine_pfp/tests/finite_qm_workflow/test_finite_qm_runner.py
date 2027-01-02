"""NO_LLM policy controls over real PFP custody/accounting; no efficacy claim."""

import json
from copy import deepcopy

import pytest

from omega_engine_pfp.tests.test_pfp_runtime import adapter, ledger_state
from omega_engine_pfp.use_cases.finite_qm_workflow import (
    FiniteQmPolicy, RunFiniteQmWorkflowUseCase,
)


SHA = "a" * 64


def host(status="HOST_ACCEPTED", **fields):
    return dict(status=status, failure_class="NONE", **fields)


def accepted():
    return host(candidate_sha256=SHA)


def failed(**fields):
    return host("PROVIDER_COMPLETED", gate_failures=["G3_WITNESS"], **fields)


def survived(**changes):
    probe = dict(candidate_sha256=SHA, valid_control=True,
                 attack_replayed=True, outcome="SURVIVED")
    probe.update(changes)
    return host(challenge=probe)


def configured(tmp_path, results, **kwargs):
    port, sends, _ = adapter(tmp_path, **kwargs)
    results, selections = iter(results), []
    port.judge = lambda _: deepcopy(next(results))
    port.configure = lambda stage, codes, digest: selections.append((stage, codes, digest))
    return port, sends, selections


def summary(path):
    return json.loads((path / "summary.json").read_bytes())


def test_two_repairs_then_challenge_reuses_shared_capture_and_settlement(tmp_path):
    port, sends, selections = configured(
        tmp_path, [failed(), failed(), accepted(), survived()], costs=["0.000001"] * 4)
    records = RunFiniteQmWorkflowUseCase().execute(port)
    assert len(records) == len(sends) == 4
    assert selections == [("P1_DERIVE", (), None),
        ("P3_REPAIR", ("G3_WITNESS",), None), ("P3_REPAIR", ("G3_WITNESS",), None),
        ("P4_CHALLENGE", (), SHA)]
    assert summary(tmp_path)["status"] == "HOST_ACCEPTED"
    assert summary(tmp_path)["cost_microusd"] == ledger_state(port)["spent"] == 4
    assert all((tmp_path / f"stage_{n}/provider_response.json").is_file() for n in range(1, 5))


def test_diagnostics_are_retained_but_only_enumerated_codes_reach_configure(tmp_path):
    port, _, selections = configured(tmp_path, [failed(judge_diagnostics="ANSWER=938456"),
                                               accepted(), survived()], costs=["0"] * 3)
    RunFiniteQmWorkflowUseCase().execute(port)
    assert selections[1] == ("P3_REPAIR", ("G3_WITNESS",), None)
    assert "938456" not in repr(selections)
    assert "938456" in (tmp_path / "stage_1/receipt.json").read_text()


@pytest.mark.parametrize("change", [dict(valid_control=False), dict(valid_control=1),
    dict(attack_replayed=False), dict(candidate_sha256="b" * 64)])
def test_challenge_needs_actual_control_attack_and_binding(tmp_path, change):
    port, sends, _ = configured(tmp_path, [accepted(), survived(**change)])
    RunFiniteQmWorkflowUseCase().execute(port)
    assert len(sends) == 2
    assert summary(tmp_path)["status"] == "CHECKER_DEFECT"


@pytest.mark.parametrize("checked,status", [(True, "TYPED_REFUSAL"),
                                           (False, "CHECKER_DEFECT"), (1, "CHECKER_DEFECT")])
def test_refusal_must_be_independently_checked_not_a_model_status(tmp_path, checked, status):
    port, sends, _ = configured(tmp_path, [host("TYPED_REFUSAL", refusal_predicate_checked=checked)])
    RunFiniteQmWorkflowUseCase().execute(port)
    assert len(sends) == 1 and summary(tmp_path)["status"] == status


def test_no_challenge_budget_cannot_be_reported_as_final_acceptance(tmp_path):
    port, sends, _ = configured(tmp_path, [accepted()])
    RunFiniteQmWorkflowUseCase(FiniteQmPolicy(max_calls=1)).execute(port)
    assert len(sends) == 1
    assert summary(tmp_path)["status"] == "PROVIDER_COMPLETED"
    assert summary(tmp_path)["failure_class"] == "CHALLENGE_NOT_RUN"


def test_failed_repair_bound_stops_before_a_fourth_candidate(tmp_path):
    port, sends, _ = configured(tmp_path, [failed()] * 4, costs=["0"] * 4)
    RunFiniteQmWorkflowUseCase().execute(port)
    assert len(sends) == 3 and summary(tmp_path)["failure_class"] == "REPAIR_BOUND"


@pytest.mark.parametrize("codes", [["G3_WITNESS: expected=42"], [], "G3_WITNESS", [True]])
def test_untrusted_feedback_never_dispatches_repair(tmp_path, codes):
    result = failed()
    result["gate_failures"] = codes
    port, sends, _ = configured(tmp_path, [result])
    RunFiniteQmWorkflowUseCase().execute(port)
    assert len(sends) == 1 and summary(tmp_path)["status"] == "CHECKER_DEFECT"


def test_transport_ambiguity_stops_and_retains_hold(tmp_path):
    port, sends, _ = configured(tmp_path, [], send_error=TimeoutError("fixture timeout"))
    assert RunFiniteQmWorkflowUseCase().execute(port) == []
    assert len(sends) == 1 and summary(tmp_path)["cost_microusd"] is None
    assert ledger_state(port)["attempts"]["1"]["state"] == "reserved"


def test_missing_cost_retains_raw_and_stops_before_repair(tmp_path):
    port, sends, _ = configured(tmp_path, [failed()], costs=[None])
    with pytest.raises(ValueError, match="MISSING_COST"):
        RunFiniteQmWorkflowUseCase().execute(port)
    assert len(sends) == 1 and (tmp_path / "stage_1/provider_response.json").exists()
    assert ledger_state(port)["attempts"]["1"]["state"] == "reserved"


@pytest.mark.parametrize("tokens", [3001, True, 0, None])
def test_output_cap_refuses_before_reservation_or_dispatch(tmp_path, tokens):
    from dataclasses import replace
    port, sends, _ = configured(tmp_path, [accepted()])
    prepare = port.prepare
    port.prepare = lambda prompt: replace(prepare(prompt), wire_body={"max_tokens": tokens})
    with pytest.raises(ValueError, match="PFP_OUTPUT_BOUND"):
        RunFiniteQmWorkflowUseCase().execute(port)
    assert sends == [] and not (tmp_path / "stage_1").exists()


def test_checked_obstruction_returns_to_repair_without_keeping_old_acceptance(tmp_path):
    obstruction = failed()
    obstruction["challenge"] = survived()["challenge"] | {"outcome": "OBSTRUCTION"}
    port, sends, selections = configured(tmp_path, [accepted(), obstruction, failed(), failed()],
                                         costs=["0"] * 4)
    RunFiniteQmWorkflowUseCase().execute(port)
    assert len(sends) == 4
    assert selections[2] == ("P3_REPAIR", ("G3_WITNESS",), None)
    assert summary(tmp_path)["status"] == "PROVIDER_COMPLETED"


def test_native_cochain_repair_and_decoy_replay_through_workflow(tmp_path):
    """Actual native arithmetic; fixture provider bytes are explicitly NO_LLM.

    This demonstrates one cochain precursor, not refusal/QM coverage or model
    efficacy. The fixture port implements the independent challenge contract.
    """
    from hashlib import sha256
    from omega_engine_pfp.tests.finite_qm_workflow.test_finite_qm_reference_workflow import (
        UNIT, certificate, reply,
    )
    from omega_engine_pfp.ffi import RustSymbolGameHost
    from omega_engine_pfp.infrastructure.finite_qm_cochain_judge import CHECKER_ID, NativeCochainJudge
    from omega_engine_pfp.infrastructure.finite_qm_prompt import prepare_finite_qm_turn
    from omega_engine_pfp.infrastructure.task_turn import prepare_task_turn
    from omega_engine_pfp.infrastructure.adapters.pfp_campaign import canonical

    unit = json.loads(UNIT.read_bytes())
    original = deepcopy(unit)
    native = NativeCochainJudge(RustSymbolGameHost())
    port, sends, _ = adapter(tmp_path, costs=["0"] * 3)
    bad = certificate()
    bad["phi1"]["num"] = 0
    decoy = certificate()
    decoy["dual_witness"][-1]["num"] = -1
    proposals = iter([bad, certificate(), dict(control=certificate(), near_miss=decoy)])
    selected, context = [], {}

    def configure(stage, codes, candidate):
        selected.append((stage, codes, candidate))
        if stage == "P4_CHALLENGE":
            turn = prepare_task_turn(system="Return a valid control and a sign-flipped near miss.",
                user=json.dumps(dict(public_input=unit["operad_slots"], accepted_candidate=context["accepted"])),
                task_id=unit["task_id"], attempt_id="fixture-challenge",
                answer_schema=dict(type="object", **{"$defs": unit["answer_schema"]["$defs"]},
                    properties={key: unit["answer_schema"]
                    for key in ("control", "near_miss")}, required=["control", "near_miss"],
                    additionalProperties=False), checker_id=CHECKER_ID)
        else:
            turn = prepare_finite_qm_turn(unit, attempt_id=f"fixture-{len(selected)}",
                                          stage_id=stage, failure_codes=codes)
            context["case"] = turn.task.case
        context.update(turn=turn, stage=stage, target=candidate)

    port.configure = configure
    port.assemble = lambda _: context["turn"].prompt
    original_send = port.send

    def send(*args):
        wire = json.loads(original_send(*args))  # also asserts durable reservation/request
        wire["choices"][0]["message"]["content"] = reply(context["turn"], next(proposals)).decode()
        return canonical(wire)

    def judge(text):
        if context["stage"] != "P4_CHALLENGE":
            checked = context["turn"].check_completion(text, judges=((CHECKER_ID, native),), require_checker=True)
            if checked["status"] == "HOST_ACCEPTED":
                context["accepted"] = checked["answer"]
                checked["candidate_sha256"] = sha256(text.encode()).hexdigest()
            elif checked["status"] == "PROVIDER_COMPLETED":
                checked["gate_failures"] = ["G3_WITNESS"]
            return checked
        probe = {}

        def challenge(_, answer):
            valid, _ = native(context["case"], answer["control"])
            near_miss, _ = native(context["case"], answer["near_miss"])
            probe.update(candidate_sha256=context["target"], valid_control=valid,
                         attack_replayed=True, outcome="SURVIVED" if valid and not near_miss else "UNRESOLVED")
            return valid and not near_miss, "NATIVE_CONTROL_AND_DECOY_REPLAYED"

        checked = context["turn"].check_completion(text, judges=((CHECKER_ID, challenge),), require_checker=True)
        return checked | {"challenge": probe}

    port.send, port.judge = send, judge
    RunFiniteQmWorkflowUseCase().execute(port)
    assert len(sends) == 3 and len(native.receipts) == 4
    assert [s[0] for s in selected] == ["P1_DERIVE", "P3_REPAIR", "P4_CHALLENGE"]
    assert summary(tmp_path)["status"] == "HOST_ACCEPTED"
    assert unit == original
    repair = json.loads((tmp_path / "stage_2/request.json").read_bytes())
    assert "expected_answer" not in json.dumps(repair)
    assert "Host residual guidance" in json.dumps(repair)


@pytest.mark.parametrize("policy", [dict(max_calls=5), dict(max_repairs=3),
                                     dict(max_calls=True), dict(max_repairs=True)])
def test_policy_is_bounded_with_exact_types(policy):
    with pytest.raises(ValueError, match="FINITE_QM_CALL_BOUND"):
        FiniteQmPolicy(**policy)


@pytest.mark.parametrize("kind,reason", [("schema","CHALLENGE_INVALID_SCHEMA"), ("control","CHALLENGE_INVALID_CONTROL")])
def test_model_challenge_errors_remain_residual_not_checker_defects(tmp_path, kind, reason):
    probe=failed()
    if kind=="schema":
        probe.update(schema_valid=False,failure_class="TASK_ENVELOPE")
    else:
        probe["challenge"]=survived()["challenge"] | dict(valid_control=False,control_replayed=True,attack_replayed=True)
    port,sends,_=configured(tmp_path,[accepted(),probe],costs=["0"]*2)
    RunFiniteQmWorkflowUseCase().execute(port)
    assert summary(tmp_path)["status"]=="PROVIDER_COMPLETED"
    assert summary(tmp_path)["failure_class"]==reason
