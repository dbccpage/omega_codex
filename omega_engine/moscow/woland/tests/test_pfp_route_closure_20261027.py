"""Routes closed under EPIC-OE-PFP-010 M3 on 2026-10-27; no provider calls."""
from dataclasses import dataclass
from pathlib import Path

import pytest

from omega_engine_woland.use_cases import code_repair_benchmark as bench


@dataclass
class _Reply:
    content: str
    cost_usd: float | None
    input_tokens: int = 3
    output_tokens: int = 4
    model: str = "vendor/model"


class _Facade:
    def __init__(self, reply):
        self.reply, self.calls = reply, []

    def complete(self, system, user):
        self.calls.append((system, user))
        return self.reply


def test_seat_turn_goes_through_the_facade_once_and_books_reported_cost():
    facade = _Facade(_Reply('{"defects": []}', 0.000125))
    parsed, cost, tokens, _ = bench._dispatch_pfp_json(facade, "sys", {"b": 1, "a": 2})
    assert parsed == {"defects": []} and tokens == 7
    assert str(cost) == "0.000125"
    assert facade.calls == [("sys", '{"a": 2, "b": 1}')]


def test_unreported_cost_halts_instead_of_booking_an_estimate():
    facade = _Facade(_Reply('{"defects": []}', None))
    with pytest.raises(RuntimeError, match="UNKNOWN_COST_HALT"):
        bench._dispatch_pfp_json(facade, "sys", {})
    assert len(facade.calls) == 1  # no silent retry


def test_live_benchmark_requires_explicit_budget_and_every_seat_facade(tmp_path):
    with pytest.raises(TypeError):
        bench.run_live_multiseed_code_repair_benchmark(tmp_path)
    with pytest.raises(ValueError, match="SEAT_FACADE_MISSING"):
        bench.run_live_multiseed_code_repair_benchmark(
            tmp_path, accounting_dir=tmp_path, max_estimated_cost_microusd_per_model=1,
            seat_facades={})


def test_live_cli_refuses_without_budget(capsys):
    with pytest.raises(SystemExit):
        bench.main(["--live", "--campaign", "missing"])
    assert "--accounting-dir" in capsys.readouterr().err


@pytest.mark.parametrize("module,function", [
    ("omega_engine_woland.infrastructure.workflow_comparison", "_live_gateway"),
    ("omega_engine_woland.infrastructure.workflow_comparison_v2", "_gateway"),
])
def test_unmediated_comparison_live_gateways_refuse(module, function, tmp_path):
    from importlib import import_module

    from omega_engine_woland.infrastructure.workflow_comparison import ComparisonStopped
    with pytest.raises(ComparisonStopped, match="PFP_MEDIATION_REQUIRED"):
        getattr(import_module(module), function)(object(), Path(tmp_path), None)


# HarnessProvider: every campaign call is a PFP task turn (prepared, then checked).

def _harness(tmp_path, text=None):
    import json

    from omega_engine.moscow.operads.domain.autopoiesis.learning import canonical
    from omega_engine_woland.tests.research.test_harness_execution import prepared

    store, spec, candidate, transport, evaluator = prepared(tmp_path)
    if text is not None:
        dispatch = transport.dispatch

        def bare(admitted):
            raw = json.loads(dispatch(admitted))
            raw["content"][0]["text"] = text
            return canonical(raw)

        transport.dispatch = bare
    return store, spec, evaluator.provider


def test_harness_call_submits_the_pfp_prepared_turn(tmp_path):
    import json
    store, _, provider = _harness(tmp_path)
    call = provider.call("Return a JSON object.", "Report.", role="inner",
                         phase="preflight", occurrence="pfp/prepared")
    assert call.status == "PROVIDER_COMPLETED"
    assert json.loads(call.content)["protocol"] == "SPK-001"  # the answer, not the envelope
    body = store.lookup("pfp/prepared/admitted")["body"]
    task = json.loads(body["messages"][0]["content"])
    assert task["task_id"] == "harness/inner" and task["attempt_id"] == "pfp/prepared"
    assert task["objective"] == "Return a JSON object." and task["input"]["prompt"] == "Report."
    assert "response schema" in body["system"]
    settled = store.lookup("pfp/prepared/settled")
    assert settled["pfp"]["schema_valid"] and settled["pfp"]["evidence_grade"] == "UNVERIFIED"


def test_harness_reply_outside_the_turn_schema_is_a_settled_refusal(tmp_path):
    import json
    store, _, provider = _harness(tmp_path, text=json.dumps({"protocol": "SPK-001"}))
    call = provider.call("Return a JSON object.", "Report.", role="inner",
                         phase="preflight", occurrence="pfp/bare")
    assert call.status == "TYPED_REFUSAL" and call.content == "" and call.cost > 0
    settled = store.lookup("pfp/bare/settled")
    assert settled["pfp"]["schema_valid"] is False
    assert settled["pfp"]["reason"] == "TASK_REPLY_SCHEMA"


def test_replay_refuses_a_body_that_is_not_its_pfp_turn():
    from omega_engine_pfp.infrastructure.adapters.harness_provider import (
        harness_turn,
        turn_of_body,
    )
    turn = harness_turn("S", "U", role="inner", occurrence="o")
    body = {"system": turn.prompt.system,
            "messages": [{"role": "user", "content": turn.prompt.user}]}
    assert turn_of_body(body, role="inner", occurrence="o").binding == turn.binding
    for role, occurrence, altered in (
        ("outer", "o", body),
        ("inner", "other", body),
        ("inner", "o", {**body, "system": "S"}),
        ("inner", "o", {**body, "messages": [{"role": "user", "content": "U"}]}),
    ):
        with pytest.raises(ValueError, match="PFP_TURN_CHANGED"):
            turn_of_body(altered, role=role, occurrence=occurrence)


def test_route_gate_requires_harness_prepare_and_check():
    from omega_engine_pfp.infrastructure.architecture_fitness import WOLAND_PFP_ROUTES
    route = WOLAND_PFP_ROUTES["omega_engine_pfp/infrastructure/adapters/harness_provider.py"]
    assert route == {"harness_turn": {"prepare_task_turn"},
                     "checked_content": {"check_completion"},
                     "HarnessProvider.call": {"harness_turn", "checked_content"}}
