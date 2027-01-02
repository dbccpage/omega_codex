"""Graph turns use actual PFP/accounting and the original native byte judges."""

import base64
import json
from pathlib import Path

import pytest

from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway
from omega_engine_woland.domain.graph_task import GraphTaskV1, read_json
from omega_engine_woland.domain.providers.types import Provider
from omega_engine_woland.infrastructure.graph_adapter import (
    GraphCandidateChecker,
    NativeGraphEvaluator,
)
from omega_engine_woland.infrastructure.providers.adapters.graph_task_adapter import GraphProviderAdapter
from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway


def task():
    return GraphTaskV1.from_bytes((Path(__file__).resolve().parents[1]
        / "_fixtures/graph/triangle_repair.json").read_bytes())


def configured(tmp_path, *, answer=None, fault=None, max_calls=4):
    declared = task()
    answer = answer if answer is not None else declared.candidate_bytes(
        declared.repair_catalog[1]).decode("utf-8")
    calls, wires = [], []

    def transport(provider, model, request):
        calls.append(request)
        if fault == "cancelled":
            raise KeyboardInterrupt("synthetic cancellation after reservation")
        prepared = json.loads(request.user)
        assert {"task_id", "attempt_id", "input_sha256"} <= set(prepared)
        reply = {key: prepared[key] for key in ("task_id", "attempt_id", "input_sha256")}
        reply["answer"] = answer
        if fault == "wrong_binding":
            reply["input_sha256"] = "0" * 64
        content = "not JSON" if fault == "malformed" else json.dumps(reply)
        raw = json.dumps({"model": "wrong/model" if fault == "wrong_model" else model,
            "id": f"graph-{len(calls)}", "choices": [{"message": {"content": content}}],
            "usage": {"prompt_tokens": 10, "completion_tokens": 20,
                "cost": None if fault == "unknown_cost" else 0.000001},
            "source": "synthetic graph wire α"}, ensure_ascii=False).encode("utf-8")
        wires.append(raw)
        return raw

    core = unbudgeted_gateway(provider=Provider.OPENROUTER, model="vendor/model",
        transport=transport, max_output_tokens=512)
    price = dict(catalog_sha256="synthetic", row=dict(id="vendor/model",
        pricing={"prompt": "0.000000001", "completion": "0.000000001"}))
    gateway = EstimatedBudgetGateway(core, model="vendor/model", price=price,
        limit_microusd=50000, max_calls=max_calls, accounting_path=tmp_path / "graph.sqlite3")
    adapter = GraphProviderAdapter(NativeGraphEvaluator(), gateway=gateway,
        provider="openrouter", model="vendor/model")
    return adapter, gateway, calls, wires


def test_bound_proposal_preserves_exact_language_and_raw_wire(tmp_path):
    adapter, gateway, calls, wires = configured(tmp_path)
    result = adapter.propose(task())
    assert result.is_ok, result
    turn = read_json(result.unwrap())
    assert turn["validation_outcome"] == "VALID"
    assert bytes.fromhex(turn["output_hex"]) == task().candidate_bytes(task().repair_catalog[1])
    exchange = turn["metadata"]["pfp_turn"]
    assert exchange["pfp"]["evidence_grade"] == "UNVERIFIED"
    assert base64.b64decode(exchange["provider_wire"]["raw_reply_base64"]) == wires[0]
    attempt = exchange["pfp"]["binding"]["attempt_id"]
    assert gateway.raw_reply(attempt) == wires[0]
    assert json.loads(bytes.fromhex(turn["request_hex"])) == exchange["request"]
    assert turn["decode_verification"]["result"]["generation_enforced"] is False
    assert len(calls) == 1


@pytest.mark.parametrize("fault", ["malformed", "wrong_binding", "unknown_cost", "wrong_model"])
def test_rejected_exchange_is_retained_and_stops_later_dispatch(tmp_path, fault):
    adapter, _, calls, wires = configured(tmp_path, fault=fault)
    result = read_json(adapter.propose(task()).unwrap())
    assert result["validation_outcome"] == "NOT_MEASURED"
    assert result["output_hex"] == "" and result["decode_receipt"] is None
    exchange = result["metadata"]["pfp_turn"]
    assert exchange["error"] and not exchange["ok"]
    assert base64.b64decode(exchange["provider_wire"]["raw_reply_base64"]) == wires[0]
    assert adapter.propose(task()).is_err
    assert len(calls) == 1


def test_valid_pfp_string_is_not_recanonicalized_into_finite_language(tmp_path):
    answer = task().candidate_bytes(task().repair_catalog[1]).decode() + " "
    adapter, _, _, _ = configured(tmp_path, answer=answer)
    turn = read_json(adapter.propose(task()).unwrap())
    exchange = turn["metadata"]["pfp_turn"]
    assert not exchange["ok"]
    assert turn["validation_outcome"] == "NOT_MEASURED"
    assert turn["output_hex"] == ""
    raw_reply = json.loads(base64.b64decode(exchange["pfp"]["raw_reply_base64"]))
    assert raw_reply["answer"] == answer


def test_critique_keeps_exact_rational_validation(tmp_path):
    declared = task()
    raw = declared.candidate_bytes(declared.repair_catalog[0])
    check = GraphCandidateChecker().check(declared, raw)
    evaluation = NativeGraphEvaluator().evaluate(declared, raw, check).unwrap()
    answer = json.dumps(dict(candidate_ref=evaluation.candidate_ref,
        obligation="CONSISTENCY", witness=["0/1"] * len(declared.edge_ids)))
    adapter, _, _, _ = configured(tmp_path, answer=answer)
    turn = read_json(adapter.critique(declared, evaluation, 0).unwrap())
    assert turn["metadata"]["pfp_turn"]["ok"]
    assert turn["validation_outcome"] == "INVALID"
    assert bytes.fromhex(turn["output_hex"]) == answer.encode()


def test_valid_critique_remains_a_proposal_for_independent_graph_checker(tmp_path):
    declared = task()
    raw = declared.candidate_bytes(declared.repair_catalog[0])
    check = GraphCandidateChecker().check(declared, raw)
    evaluator = NativeGraphEvaluator()
    evaluation = evaluator.evaluate(declared, raw, check).unwrap()
    answer = json.dumps(dict(candidate_ref=evaluation.candidate_ref,
        obligation="NONE", witness=[]))
    adapter, _, _, _ = configured(tmp_path, answer=answer)
    turn = read_json(adapter.critique(declared, evaluation, 0).unwrap())
    assert turn["validation_outcome"] == "VALID"
    assert turn["metadata"]["pfp_turn"]["pfp"]["evidence_grade"] == "UNVERIFIED"
    challenged = read_json(evaluator.challenge(declared, evaluation,
        bytes.fromhex(turn["output_hex"])).unwrap())
    assert challenged["valid"] is False


def test_escaped_inner_surrogate_retains_serializable_failed_exchange(tmp_path):
    declared = task()
    raw = declared.candidate_bytes(declared.repair_catalog[0])
    check = GraphCandidateChecker().check(declared, raw)
    evaluation = NativeGraphEvaluator().evaluate(declared, raw, check).unwrap()
    adapter, _, calls, wires = configured(tmp_path, answer="\ud800")
    turn = read_json(adapter.critique(declared, evaluation, 0).unwrap())
    exchange = turn["metadata"]["pfp_turn"]
    assert exchange["error"] == "GRAPH_ANSWER_UTF8_INVALID"
    assert exchange["pfp"]["answer_json_ascii"] == '"\\ud800"'
    assert base64.b64decode(exchange["provider_wire"]["raw_reply_base64"]) == wires[0]
    assert turn["output_hex"] == "" and turn["validation_outcome"] == "NOT_MEASURED"
    assert adapter.critique(declared, evaluation, 1).is_err
    assert len(calls) == 1


def test_failed_provider_turn_persists_and_original_graph_evidence_replays(tmp_path):
    from omega_engine_woland.infrastructure.graph_persistence import GraphRunPersistence
    from omega_engine_woland.infrastructure.graph_replay_adapter import GraphLearningAdapter
    from omega_engine_woland.runtime import replay_graph_run
    from omega_engine_woland.use_cases.run_graph import RunGraphTask

    adapter, _, calls, wires = configured(tmp_path, fault="unknown_cost")
    evaluator = NativeGraphEvaluator()
    run = RunGraphTask(checker=GraphCandidateChecker(), evaluator=evaluator,
        model=adapter, learning=GraphLearningAdapter(evaluator),
        persistence=GraphRunPersistence(tmp_path / "runs")).execute(task(), "repair").unwrap()
    summary = read_json((Path(run.directory) / "summary.json").read_bytes())
    failed = summary["result"]["model_turns"][0]
    assert failed["validation_outcome"] == "NOT_MEASURED"
    assert base64.b64decode(failed["metadata"]["pfp_turn"]["provider_wire"]["raw_reply_base64"]) == wires[0]
    replay = replay_graph_run(run.directory, run.receipt_ref).unwrap()
    assert replay.to_dict() == read_json(run.result.harvest_bytes)
    folder = Path(run.directory)
    assert (folder / "mam").is_dir()
    from omega_engine_woland.infrastructure.teamwork_reporting import read_checkpoint_reports
    checkpoint = next((tmp_path / "runs" / "working").glob("*/state.json"))
    assert read_checkpoint_reports(checkpoint)["status"] == "MATERIALIZED"
    # Additional top-level bytes must not be admitted by the MAM exception.
    extra = folder / "extra.json"
    extra.write_bytes(b"{}")
    assert replay_graph_run(run.directory, run.receipt_ref).is_err
    extra.unlink()
    # The native verifier must still reject altered optional projections.
    projection = next((folder / "mam").glob("*.md"))
    projection.write_bytes(projection.read_bytes() + b"tamper")
    assert replay_graph_run(run.directory, run.receipt_ref).is_err
    assert len(calls) == 1


def test_cancellation_keeps_existing_unknown_attempt_and_stops_dispatch(tmp_path):
    adapter, gateway, calls, _ = configured(tmp_path, fault="cancelled")
    with pytest.raises(KeyboardInterrupt, match="synthetic cancellation"):
        adapter.propose(task())
    assert adapter.propose(task()).is_err
    assert len(calls) == 1
    with gateway.ledger.transaction(gateway.limit) as state:
        claims = list(state["action_claims"].values())
    assert len(claims) == 1 and claims[0]["state"] == "outcome_unknown"


def test_unique_turns_share_existing_call_allowance_across_adapters(tmp_path):
    adapter, gateway, calls, _ = configured(tmp_path, max_calls=2)
    first = read_json(adapter.propose(task()).unwrap())["metadata"]["pfp_turn"]
    other = GraphProviderAdapter(NativeGraphEvaluator(), gateway=gateway,
        provider="openrouter", model="vendor/model")
    second = read_json(other.propose(task()).unwrap())["metadata"]["pfp_turn"]
    assert first["pfp"]["binding"]["attempt_id"] != second["pfp"]["binding"]["attempt_id"]
    final = read_json(other.propose(task()).unwrap())["metadata"]["pfp_turn"]
    assert final["error"] == "CALL_ALLOWANCE_EXHAUSTED"
    assert len(calls) == 2


def test_unaccounted_or_wrong_provider_is_refused_before_dispatch(tmp_path):
    class DirectGateway:
        def complete(self, *args, **kwargs):
            pytest.fail("unaccounted sender called")

    with pytest.raises(ValueError, match="PFP_ACCOUNTED_GATEWAY_REQUIRED"):
        GraphProviderAdapter(NativeGraphEvaluator(), gateway=DirectGateway(),
            provider="openrouter", model="vendor/model")
    _, gateway, calls, _ = configured(tmp_path)
    with pytest.raises(ValueError, match="GRAPH_PROVIDER_MODE_MISMATCH"):
        GraphProviderAdapter(NativeGraphEvaluator(), gateway=gateway,
            provider="anthropic", model="vendor/model")
    assert not calls

def test_invalid_graph_answer_does_not_stop_the_next_dispatch(tmp_path):
    """A host-invalid measured answer stays recorded and the next round still dispatches."""
    adapter, _, calls, _ = configured(tmp_path, answer="not-json")
    declared = task()
    kwargs = dict(task=declared, role="critique", user={"candidate_ref": "x"},
        schema={"type": "object"}, language=b"{}", fixture_output=b"{}",
        validation_method="graph-challenge.v1")
    first = adapter._turn(**kwargs)
    assert first.is_ok, first
    assert read_json(first.unwrap())["output_hex"]
    second = adapter._turn(**kwargs)
    assert second.is_ok, second
    assert len(calls) == 2
