"""Actual output validation, unavailable verifier, CLI and dependency fences."""

import ast
from pathlib import Path

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.domain.ports.decode_control_port import DecodeControlReceiptV2
from omega_engine_woland.domain.graph_task import GraphTaskV1, read_json
from omega_engine_woland.domain.intelligence_mining import canonical_bytes
from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure.graph_adapter import NativeGraphEvaluator
from omega_engine_woland.infrastructure.providers.adapters.graph_task_adapter import (
    GraphProviderAdapter,
)


def task():
    return GraphTaskV1.from_bytes(
        (
            Path(__file__).resolve().parents[1] / "_fixtures" / "graph" / "triangle_repair.json"
        ).read_bytes()
    )


def test_v2_actual_bytes_hash_and_native_validator_required():
    declared = task()
    raw = declared.candidate_bytes(declared.repair_catalog[1])
    language = canonical_bytes(
        {
            "schema_version": "omega.symbol_game.finite-output-language.v1",
            "sentences_hex": [raw.hex()],
        }
    )
    receipt = DecodeControlReceiptV2(b"request", raw, language, "VALID")
    evaluator = NativeGraphEvaluator()
    assert (
        evaluator.invoke("verify_decode_receipt_v2", receipt.to_dict()).unwrap()["result"][
            "output_valid"
        ]
        is True
    )
    corrupt = receipt.to_dict()
    corrupt["output_hex"] = b"malformed".hex()
    failure = evaluator.invoke("verify_decode_receipt_v2", corrupt)
    assert failure.is_err
    assert failure.error.code == "DECODE_CONTROL_REFUSED"
    assert failure.error.message == "DECODE_V2_DIGEST_MISMATCH"
    invalid = DecodeControlReceiptV2(b"request", b"malformed", language, "VALID")
    assert evaluator.invoke("verify_decode_receipt_v2", invalid.to_dict()).is_err
    invalid = DecodeControlReceiptV2(b"request", b"malformed", language, "INVALID")
    assert (
        evaluator.invoke("verify_decode_receipt_v2", invalid.to_dict()).unwrap()["result"][
            "output_valid"
        ]
        is False
    )


def test_fixture_configuration_is_explicit_and_v2_retains_actual_output():
    evaluator = NativeGraphEvaluator()
    assert GraphProviderAdapter(evaluator).propose(task()).is_err
    turn = read_json(GraphProviderAdapter(evaluator, fixture_mode=True).propose(task()).unwrap())
    assert turn["output_hex"] == turn["decode_receipt"]["output_hex"]
    assert turn["decode_receipt"]["enforcement"] == "FIXTURE"
    assert turn["decode_receipt"]["tokenizer_profile"] is None
    assert turn["decode_verification"]["result"]["generation_enforced"] is False


def test_actual_candidate_outside_finite_language_cannot_be_verified():
    from omega_engine_woland.domain.evidence import CheckerVerdict
    from omega_engine_woland.infrastructure.graph_adapter import GraphCandidateChecker

    declared = task()
    raw = declared.candidate_bytes(declared.repair_catalog[1]) + b" "
    check = GraphCandidateChecker().check(declared, raw)
    assert check.verdict is CheckerVerdict.REJECTED
    assert "CANDIDATE_LANGUAGE_VIOLATION" in check.reason


@pytest.mark.parametrize("failure", ["verifier_missing", "mismatched_digest", "malformed_output"])
def test_bad_native_evidence_never_produces_verified_graph(tmp_path, failure):
    from omega_engine_woland.runtime import build_graph_service

    real = NativeGraphEvaluator()

    class FaultyHost:
        def invoke_runtime(self, action, payload):
            if action == "graph_verify" and failure == "verifier_missing":
                return Ok({"success": False, "action": action, "error": "missing verifier"})
            result = real.invoke(action, payload)
            if action == "graph_evaluate" and result.is_ok:
                if failure == "mismatched_digest":
                    result.unwrap()["result"]["input_digest"] = "0" * 64
                elif failure == "malformed_output":
                    return Ok({"success": True, "action": action, "result": "not evidence"})
            return result

    result = (
        build_graph_service(tmp_path, host=FaultyHost()).run_graph(task(), "repair").unwrap().result
    )
    assert not result.original.native_evidence_bytes
    assert not result.search_complete and not result.optimality_certified
    assert result.selected_candidate_ref is None


def test_production_graph_never_uses_fixed_demonstration(monkeypatch, tmp_path):
    from omega_engine_pfp.use_cases import symbol_game_runner
    from omega_engine_woland.runtime import build_graph_service

    monkeypatch.setattr(symbol_game_runner, "require_rust_functional", lambda *_: None)
    with pytest.raises(ValueError, match="PRODUCTION_GRAPH_UNSUPPORTED"):
        symbol_game_runner.SymbolGameRunnerUseCase().run_problem(task(), fixture_mode=True)
    with pytest.raises(RuntimeError, match="FIXTURE_ONLY"):
        symbol_game_runner.SymbolGameRunnerUseCase().run_problem("anything")
    monkeypatch.setattr(
        symbol_game_runner.SymbolGameRunnerUseCase,
        "run_problem",
        lambda *_args, **_kwargs: pytest.fail("fixed demonstration was used"),
    )
    assert (
        build_graph_service(tmp_path)
        .run_graph(task(), "repair")
        .unwrap()
        .result.optimality_certified
    )


def test_graph_cli_runs_and_replays_pinned_five_file_output(tmp_path, capsys):
    fixture = Path(__file__).resolve().parents[1] / "_fixtures" / "graph" / "triangle_repair.json"
    assert (
        main(
            [
                "run-graph",
                "--task",
                str(fixture),
                "--mode",
                "repair",
                "--output-dir",
                str(tmp_path),
                "--fixture",
            ]
        )
        == 0
    )
    output = read_json(capsys.readouterr().out.encode())
    assert output["original_diagnosis"]["phi1"] == "1"
    assert output["selected_repair"]["measurement"]["phi1"] == "0"
    assert (
        main(
            [
                "replay-graph",
                "--run-dir",
                output["run_directory"],
                "--receipt-ref",
                output["receipt_ref"],
            ]
        )
        == 0
    )
    assert "SKILL" in {
        row["kind"] for row in read_json(capsys.readouterr().out.encode())["candidates"]
    }


def test_live_graph_factory_refuses_before_task_read_or_module_import(tmp_path, capsys):
    result = main(
        [
            "run-graph",
            "--task",
            str(tmp_path / "missing-task.json"),
            "--mode",
            "repair",
            "--output-dir",
            str(tmp_path / "runs"),
            "--gateway-factory",
            "module_that_must_not_be_imported:factory",
            "--provider",
            "provider",
            "--model",
            "model",
        ]
    )
    assert result == 2
    assert "GRAPH_INSTRUCTION_INGRESS_UNBOUND" in capsys.readouterr().err
    assert not (tmp_path / "runs").exists()


def test_programmatic_live_graph_gateway_is_unbound(tmp_path):
    from omega_engine_woland.runtime import build_graph_service

    with pytest.raises(ValueError, match="GRAPH_INSTRUCTION_INGRESS_UNBOUND"):
        build_graph_service(tmp_path, gateway=object(), provider="provider", model="model")


@pytest.mark.parametrize("outcome", ["INVALID", "NOT_MEASURED"])
def test_unchecked_turn_is_retained_without_reaching_graph_judges(tmp_path, outcome):
    from omega_engine_woland.infrastructure.graph_adapter import GraphCandidateChecker
    from omega_engine_woland.infrastructure.graph_persistence import GraphRunPersistence
    from omega_engine_woland.use_cases.run_graph import RunGraphTask

    raw = b"unchecked provider proposal"
    turn = canonical_bytes({
        "output_hex": raw.hex(), "validation_outcome": outcome,
        "metadata": {"pfp_turn": {"ok": False, "raw_body": "actual rejected wire"}},
    })

    class UncheckedModel:
        def propose(self, task):
            return Ok(turn)

        def critique(self, task, evaluation, round_index):
            return Ok(turn)

    class OriginalChecker(GraphCandidateChecker):
        def check(self, declared, candidate):
            assert candidate != raw, "unchecked reply reached the graph checker"
            return super().check(declared, candidate)

    class OriginalEvaluator(NativeGraphEvaluator):
        def challenge(self, task, evaluation, challenge_bytes):
            pytest.fail("unchecked reply reached the native challenge judge")

    run = RunGraphTask(checker=OriginalChecker(), evaluator=OriginalEvaluator(),
        persistence=GraphRunPersistence(tmp_path), model=UncheckedModel()).execute(
            task(), "repair").unwrap()
    assert run.result.search_complete
    assert run.result.model_turns == (turn,)
    challenges = [read_json(item) for item in run.result.challenges]
    assert len(challenges) == task().critique_rounds
    assert all(item["turn"] == read_json(turn) for item in challenges)
    assert all(item["replay"]["code"] == "GRAPH_MODEL_TURN_UNCHECKED" for item in challenges)
    assert read_json(run.result.metrics_bytes)["well_formed_critic_responses"] == 0
    saved = read_json((Path(run.directory) / "summary.json").read_bytes())["result"]
    assert saved["model_turns"][0]["metadata"]["pfp_turn"]["raw_body"] == "actual rejected wire"


def test_graph_domain_and_use_case_dependencies_point_inward():
    root = Path(__file__).resolve().parents[1]
    files = [
        root / "domain" / "graph_task.py",
        root / "domain" / "graph_ports.py",
        root / "use_cases" / "run_graph.py",
    ]
    forbidden = {
        "infrastructure",
        "controllers",
        "entrypoints",
        "runtime",
        "requests",
        "subprocess",
    }
    for path in files:
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                modules = [alias.name for alias in node.names]
            elif isinstance(node, ast.ImportFrom):
                modules = [node.module or ""]
            else:
                continue
            assert all(not (set(module.split(".")) & forbidden) for module in modules), path


def test_model_agreement_has_no_certificate_weight(tmp_path):
    from omega_engine_woland.infrastructure.graph_adapter import refusal
    from omega_engine_woland.runtime import build_graph_service

    class MissingReplay:
        def invoke_runtime(self, action, payload):
            return refusal("UNAVAILABLE", "native verifier missing")

    result = (
        build_graph_service(tmp_path, host=MissingReplay(), fixture_mode=True)
        .run_graph(task(), "repair")
        .unwrap()
        .result
    )
    assert result.selected_candidate_ref is None
    assert not result.optimality_certified
    assert all(not row.verified_repair for row in result.evaluations)
