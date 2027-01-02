"""Retired compatibility API and actual canonical PFP matrix composition.

All model replies, usage and prices are synthetic test data. Original judges run
against public solver answers; these checks are not live model quality evidence.
"""

from __future__ import annotations

import base64
import json
import time
import urllib.request
from hashlib import sha256

import pytest

from omega_engine_pfp.infrastructure import synthesis_matrix as mrs
from omega_engine_pfp.tests.matrix_fixture import make_solver_gateway
from omega_engine_woland.infrastructure.matrix_transport_adapter import (
    MatrixAccountingLedger,
    MatrixTurnRecord,
    WolandMatrixTransportAdapter,
)

MODEL = "openai/gpt-4o-mini"


@pytest.fixture(autouse=True)
def no_network(monkeypatch):
    def forbidden(*args, **kwargs):
        pytest.fail("synthetic matrix composition attempted network access")

    monkeypatch.setattr(urllib.request, "urlopen", forbidden)


def _solve(case):
    return dict(case_id=case["case_id"], status="ACCEPTED", solution=[1, 2, 3])


def _gateway(tmp_path, **options):
    return make_solver_gateway(tmp_path, _solve, model=MODEL,
        max_output_tokens=256, **options)


def _send(gateway, index=1):
    return mrs.call_model("", MODEL, "Solve the public task.",
        json.dumps(dict(case_id=f"case_{index:02d}", value=index)),
        max_tokens=256, title="Canonical matrix composition", gateway=gateway,
        task_id="matrix-regression", attempt_id=f"matrix-case-{index}")


def _assert_wire(row, raw, gateway, attempt):
    wire = row["provider_wire"] if isinstance(row, dict) else row.provider_wire
    body = row["raw_body"] if isinstance(row, dict) else row.raw_body
    assert base64.b64decode(wire["raw_reply_base64"]) == raw
    assert wire["raw_reply_sha256"] == sha256(raw).hexdigest()
    assert body.encode("utf-8") == raw
    assert gateway.raw_reply(attempt) == raw


def _records(directory, model):
    return [json.loads(line) for line in
        (directory / f"records_{mrs._safe(model)}.jsonl").read_text(encoding="utf-8").splitlines()]


def test_duplicate_adapter_refuses_before_credentials_or_transport(monkeypatch):
    def forbidden(*args, **kwargs):
        pytest.fail("retired adapter touched credentials or a transport")

    from omega_engine_woland.infrastructure import matrix_transport_adapter as module

    monkeypatch.setattr(module, "LiveOpenRouterSymbolGameTransport", forbidden)
    for kwargs in ({}, {"transport": object(), "api_key": "synthetic", "max_calls": 1}):
        with pytest.raises(mrs.RunnerRefusal) as refusal:
            WolandMatrixTransportAdapter(**kwargs)
        assert refusal.value.code == "WOLAND_MATRIX_TRANSPORT_RETIRED"
    # Even a previously created/unpickled compatibility instance cannot dispatch.
    adapter = object.__new__(WolandMatrixTransportAdapter)
    with pytest.raises(mrs.RunnerRefusal, match="WOLAND_MATRIX_TRANSPORT_RETIRED"):
        adapter("unused", {}, {}, 1)


def test_historical_report_data_api_remains_observational():
    record = MatrixTurnRecord(1, MODEL, 10, 20, 30, 0.000001, 0.01, 200)
    ledger = MatrixAccountingLedger(total_calls=1, prompt_tokens=10,
        completion_tokens=20, total_tokens=30, total_cost_usd=0.000001,
        records=[record])
    assert ledger.to_dict() == dict(authority_effect="None", total_calls=1,
        prompt_tokens=10, completion_tokens=20, total_tokens=30,
        total_cost_usd=0.000001, records_count=1, errors_count=0)
    assert record.authority_effect == "None"


def test_zero_bypass_urllib_never_called(tmp_path):
    gateway, fixture = _gateway(tmp_path)
    exchange = _send(gateway)
    assert exchange.ok and not exchange.stop
    assert json.loads(exchange.content) == _solve(dict(case_id="case_01"))
    assert exchange.http_status is None  # No fabricated HTTP status or completion ID.
    assert exchange.finish_reason == "stop"
    assert exchange.usage == dict(prompt_tokens=10, completion_tokens=20,
        cost=0.000001, generation_id="synthetic-matrix-1")
    assert exchange.attempt_state == "CompletedSettled"
    assert exchange.pfp["schema_valid"] and exchange.pfp["failure_class"] == "NONE"
    assert exchange.pfp["evidence_grade"] == "UNVERIFIED"
    prepared = json.loads(fixture.calls[0].user)
    assert prepared["input"]["prompt"] == json.dumps(dict(case_id="case_01", value=1))
    assert prepared["attempt_id"] == "matrix-case-1"
    assert exchange.request["max_tokens"] == 256
    assert exchange.request["provider"] == dict(allow_fallbacks=False, require_parameters=True)
    _assert_wire(exchange, fixture.raw[0], gateway, "matrix-case-1")


def test_cumulative_accounting_custody(tmp_path):
    gateway, fixture = _gateway(tmp_path, input_tokens=100, output_tokens=50)
    exchanges = [_send(gateway, i) for i in range(1, 4)]
    assert all(row.ok for row in exchanges)
    assert sum(row.usage["prompt_tokens"] for row in exchanges) == 300
    assert sum(row.usage["completion_tokens"] for row in exchanges) == 150
    assert len(fixture.calls) == 3
    assert sum(row.usage["cost"] for row in exchanges) == pytest.approx(0.000003)
    for index, row in enumerate(exchanges, 1):
        assert row.usage["generation_id"] == f"synthetic-matrix-{index}"
        _assert_wire(row, fixture.raw[index - 1], gateway, f"matrix-case-{index}")
        assert gateway.action(f"matrix-case-{index}")["state"] == "settled"
    with gateway.ledger.transaction(gateway.limit) as state:
        assert state["spent"] == 3
        assert len(state["attempts"]) == 3


def test_fail_closed_budget_ceiling_max_calls(tmp_path):
    gateway, fixture = _gateway(tmp_path, max_calls=2)
    assert _send(gateway, 1).ok and _send(gateway, 2).ok
    refused = _send(gateway, 3)
    assert not refused.ok and refused.stop
    assert refused.error == "CALL_ALLOWANCE_EXHAUSTED"
    assert refused.http_status is None and refused.raw_body is None
    assert len(fixture.calls) == 2


def test_fail_closed_budget_ceiling_max_cost_before_dispatch(tmp_path):
    # The synthetic transport can cost at most 1000 microUSD; allowance is 500.
    # The old wrapper sent first and only refused after exceeding its ceiling.
    gateway, fixture = _gateway(tmp_path, hard_budget=True,
        limit_microusd=500, liability_microusd=1000)
    refused = _send(gateway)
    assert not refused.ok and refused.stop and refused.error == "BUDGET_EXCEEDED"
    assert not fixture.calls and refused.raw_body is None
    assert gateway.budget.spent_microusd == 0


def test_transport_exception_recorded_as_infra_error(tmp_path):
    gateway, fixture = _gateway(tmp_path, failure=ConnectionResetError("synthetic dropped reply"))
    exchange = _send(gateway)
    assert not exchange.ok and exchange.stop
    assert exchange.http_status is None and exchange.raw_body is None
    assert mrs.score_exchange(dict(case_id="original"), "case_01", exchange,
        checkers=())["outcome"] == mrs.OUTCOME_INFRA_ERROR
    assert _send(gateway, 2).error == "UNRECONCILED_ATTEMPT"
    assert len(fixture.calls) == 1


@pytest.mark.parametrize("raw", ["not JSON", "{}",
    '{"task_id":"wrong","attempt_id":"wrong","input_sha256":"wrong","answer":{}}'])
def test_malformed_or_wrong_binding_is_not_a_judge_answer(tmp_path, raw):
    gateway, fixture = _gateway(tmp_path, raw_content=raw)
    exchange = _send(gateway)
    assert not exchange.ok and exchange.content is None
    assert exchange.pfp["failure_class"] != "NONE"
    def forbidden_judge(*args):
        pytest.fail("unbound provider output reached a judge")
    record = mrs.score_exchange(dict(case_id="original"), "case_01", exchange,
        checkers=[("must-not-run", forbidden_judge)])
    assert record["outcome"] == mrs.OUTCOME_INFRA_ERROR
    assert "checkers" not in record
    _assert_wire(exchange, fixture.raw[0], gateway, "matrix-case-1")


def _spec():
    def simple_checker(case, answer):
        return (answer.get("case_id") == case["case_id"] and
            answer.get("solution") == [1, 2, 3], "EXACT_SOLUTION")
    return mrs.MatrixSpec(challenge="C999_TEST_CHALLENGE",
        system_prompt="Solve test cases.", instruction="Provide solution.",
        cases=[dict(case_id="c999_01", val=10), dict(case_id="c999_02", val=20)],
        checkers=[("exact", simple_checker)],
        models=[dict(id=MODEL, name="GPT-4o-Mini")], max_tokens=256)


def test_end_to_end_run_matrix_with_accounted_pfp(tmp_path):
    gateway, fixture = _gateway(tmp_path, input_tokens=25, output_tokens=15)
    output = tmp_path / "results"
    summary = mrs.run_matrix(_spec(), output, gateways={MODEL: gateway}, pause_s=0)
    assert summary["challenge"] == "C999_TEST_CHALLENGE"
    assert summary["models"][MODEL]["accepted"] == 2
    assert summary["models"][MODEL]["scored"] == 2
    assert summary["models"][MODEL]["total"] == 2
    assert summary["attempted"] == 2 and summary["stop_reason"] is None
    assert (output / "run.json").exists() and (output / "summary.json").exists()
    records = _records(output, MODEL)
    assert len(records) == len(fixture.calls) == 2
    assert sum(r["usage"]["prompt_tokens"] + r["usage"]["completion_tokens"] for r in records) == 80
    for record, raw, request in zip(records, fixture.raw, fixture.calls, strict=True):
        assert record["outcome"] == mrs.OUTCOME_ACCEPTED
        assert record["usage"]["prompt_tokens"] == 25
        assert record["usage"]["completion_tokens"] == 15
        assert record["usage"]["cost"] == 0.000001
        assert all(check["ok"] for check in record["checkers"])
        _assert_wire(record, raw, gateway, json.loads(request.user)["attempt_id"])


def test_unknown_cost_stops_matrix_and_preserves_actual_reply(tmp_path):
    gateway, fixture = _gateway(tmp_path, cost=None)
    output = tmp_path / "unknown"
    summary = mrs.run_matrix(_spec(), output, gateways={MODEL: gateway}, pause_s=0)
    assert summary["planned"] == 2 and summary["attempted"] == 1
    assert summary["stop_reason"] == "CompletedCostUnknown"
    records = _records(output, MODEL)
    assert len(records) == len(fixture.calls) == 1
    assert records[0]["outcome"] == mrs.OUTCOME_INFRA_ERROR
    assert records[0]["usage"]["cost"] is None and records[0]["content"] is None
    _assert_wire(records[0], fixture.raw[0], gateway, json.loads(fixture.calls[0].user)["attempt_id"])
    assert _send(gateway, 2).error == "UNRECONCILED_ATTEMPT"
    assert len(fixture.calls) == 1


def _assert_c059(output, summary, model, gateway, fixture, max_tokens):
    assert summary["challenge"] == "C059: SQL Synthesis under Three-Valued-Logic Fences"
    result = summary["models"][model]
    assert result["total"] == result["scored"] == 10
    assert result["accepted"] == 8 and result["warranted_refusals"] == 2
    assert all(result["counts"][outcome] == 0 for outcome in
        (mrs.OUTCOME_INFRA_ERROR, mrs.OUTCOME_CHECKER_DEFECT, mrs.OUTCOME_REJECTED))
    assert summary["attempted"] == 10 and summary["stop_reason"] is None
    run = json.loads((output / "run.json").read_text(encoding="utf-8"))
    assert run["max_output_tokens"] == max_tokens and run["case_count"] == 10
    records = _records(output, model)
    assert len(records) == len(fixture.calls) == 10
    assert sum(r["usage"]["prompt_tokens"] for r in records) == 500
    assert sum(r["usage"]["completion_tokens"] for r in records) == 300
    assert sum(r["usage"]["cost"] for r in records) == pytest.approx(0.00001)
    for index, (record, raw, request, public) in enumerate(
        zip(records, fixture.raw, fixture.calls, fixture.cases, strict=True)):
        assert record["outcome"] == (mrs.OUTCOME_ACCEPTED if index < 8 else mrs.OUTCOME_WARRANTED_REFUSAL)
        assert len(record["checkers"]) == 2 and all(check["ok"] for check in record["checkers"])
        assert record["usage"]["prompt_tokens"] == 50 and record["usage"]["completion_tokens"] == 30
        assert record["request"]["max_tokens"] == max_tokens
        assert record["pfp"]["schema_valid"] and record["pfp"]["evidence_grade"] == "UNVERIFIED"
        assert "test_databases" not in public
        assert public["case_id"] == f"case_{index + 1:02d}"
        _assert_wire(record, raw, gateway, json.loads(request.user)["attempt_id"])


def test_c059_matrix_runner_wiring_integration(tmp_path, monkeypatch):
    from omega_engine_woland.tests.pilots.c059_sql_null_total_query_synthesis import run_c059_matrix as c059
    from omega_engine_woland.tests.pilots.c059_sql_null_total_query_synthesis.reference_solver.solver import solve

    model = "meta-llama/llama-3.1-8b-instruct"
    assert c059.SPEC.max_tokens == 8192 and len(c059.SPEC.cases) == 10
    # Full original scope: synthetic hard liability; never a vendor cap claim.
    gateway, fixture = make_solver_gateway(tmp_path / "full", solve, model=model,
        max_output_tokens=c059.SPEC.max_tokens, input_tokens=50, output_tokens=30,
        hard_budget=True, max_calls=10)
    output = tmp_path / "c059-full"
    summary = mrs.run_matrix(c059.SPEC, output, model_ids=[model],
        gateways={model: gateway}, pause_s=0)
    _assert_c059(output, summary, model, gateway, fixture, 8192)
    assert gateway.budget.spent_microusd == 10000  # Held maximum liabilities, not reported cost.

    # CLI uses its existing estimated-budget path with a declared 256-token bound.
    # It still executes all 10 cases; it does not claim original 8192 output scope.
    cli_gateway, cli_fixture = make_solver_gateway(tmp_path / "cli", solve, model=model,
        max_output_tokens=256, input_tokens=50, output_tokens=30, max_calls=10)
    def factory(models, **kwargs):
        assert models == [model]
        assert kwargs["max_output_tokens"] == 256 and kwargs["max_calls"] == 10
        assert kwargs["max_estimated_cost_microusd"] == 50000
        return {model: cli_gateway}
    monkeypatch.setattr(mrs, "make_pilot_gateways", factory)
    monkeypatch.setattr(time, "sleep", lambda _: None)
    cli_output = tmp_path / "c059-cli-bounded"
    assert c059.main(c059.SPEC, argv=["--output-dir", str(cli_output), "--model", model,
        "--max-estimated-cost-microusd", "50000", "--max-provider-calls", "10",
        "--max-output-tokens", "256"]) == 0
    cli_summary = json.loads((cli_output / "summary.json").read_text(encoding="utf-8"))
    _assert_c059(cli_output, cli_summary, model, cli_gateway, cli_fixture, 256)
    cli_run = json.loads((cli_output / "run.json").read_text(encoding="utf-8"))
    assert cli_run["notes"]["original_max_output_tokens"] == 8192
    assert cli_run["notes"]["original_case_count"] == 10
