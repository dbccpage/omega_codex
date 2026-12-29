"""Registered witness transport through the operator-selected teamwork reuse entry point."""

from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

import pytest

from omega_engine_woland.entrypoints import checked_reuse_cli, teamwork_cli
from omega_engine_woland.use_cases.checked_ddc_reuse import load_checked_reuse_registry

VECTORS = Path(__file__).with_name("fixtures") / "triangle_transport_v2.json"
CHECKER = Path(__file__).resolve().parents[2] / "domain" / "swarm_triangle.py"
RULE = "binary-whole-complement.v1"


def _bytes(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def _sha(data):
    return hashlib.sha256(data).hexdigest()


def _file(path):
    return {"path": str(path), "sha256": _sha(path.read_bytes())}


def _case(directory, family, witness, *, checker=CHECKER):
    directory.mkdir()
    terms, candidate, policy = (directory / name for name in ("source.json", "candidate.json", "policy.json"))
    terms.write_bytes(_bytes({"family": family}))
    proposal = {"claim": "exists"} if witness is None else {"claim": "exists", "witness": witness}
    candidate.write_bytes(_bytes(proposal))
    policy.write_bytes(_bytes({"version": "2026-11-20", "permitted_claims": ["exists", "empty"]}))
    recipe = {"recipe_id": "triangle-complement", "family": family, "rule_id": RULE, "source": _file(terms),
              "policy": _file(policy), "source_candidate": _file(candidate), "checker": _file(checker)}
    registry = directory / "operator-registry.json"
    registry.write_bytes(_bytes({"schema_version": "omega.woland.checked-reuse-registry.v2", "recipes": [recipe]}))
    return registry


def _run(registry, *, seed=None, output_name="target.json", receipt_name="receipt.json"):
    recipe = json.loads(registry.read_bytes())["recipes"][0]
    output = registry.parent / output_name
    receipt = registry.parent / receipt_name
    status = teamwork_cli.main([
        "reuse", "--registry", str(registry), "--registry-sha256", _sha(registry.read_bytes()),
        "--recipe-id", recipe["recipe_id"], "--seed", seed or recipe["family"],
        "--premises", recipe["source"]["path"], "--contract-sha256", recipe["policy"]["sha256"],
        "--output", str(output), "--receipt", str(receipt), "--check-command", sys.executable, "-B",
        recipe["checker"]["path"], "{candidate}", "{source}", "{policy}",
    ])
    return status, output, json.loads(receipt.read_bytes()) if receipt.exists() else None


def _observe_operations(monkeypatch):
    from omega_engine_woland.use_cases import triangle_transport

    observed = []
    original_process = checked_reuse_cli.run_triangle_check
    original_rule = triangle_transport.registered_witness_rewrite

    def process(candidate, source, policy, checker):
        value = json.loads(candidate.read_bytes())
        result = original_process(candidate, source, policy, checker)
        observed.append(("check", value.get("witness"), result.returncode))
        return result

    def rewrite(recipe, witness):
        observed.append(("rewrite", witness))
        return original_rule(recipe, witness)

    monkeypatch.setattr(checked_reuse_cli, "run_triangle_check", process)
    monkeypatch.setattr(triangle_transport, "registered_witness_rewrite", rewrite)
    return observed


@pytest.mark.parametrize(("old", "new"), [("000", "111"), ("111", "000")])
def test_triangle_witness_transport_complement_rechecks_target(tmp_path, monkeypatch, old, new):
    registry = _case(tmp_path / "registered", "equality", old)
    operations = _observe_operations(monkeypatch)
    code, output, receipt = _run(registry)
    assert code == 0 and receipt["ok"] is True
    result = receipt["result"]
    assert json.loads(output.read_bytes()) == {"claim": "exists", "witness": new}
    assert operations == [("check", old, 0), ("rewrite", old), ("check", new, 0)]
    assert result["rule_id"] == RULE and result["family"] == "equality"
    assert result["source_check"]["check_id"] != result["target_check"]["check_id"]
    assert result["source_check"]["terms_sha256"] == result["target_check"]["terms_sha256"]
    assert result["target_check"]["candidate_sha256"] == _sha(output.read_bytes())
    assert result["provider_calls"] == 0 and result["authority_effect"] == "None"


def test_triangle_witness_transport_broken_rewrite_refused(tmp_path, monkeypatch):
    from omega_engine_woland.use_cases import triangle_transport

    registry = _case(tmp_path / "broken", "equality", "000")
    monkeypatch.setattr(triangle_transport, "registered_witness_rewrite", lambda recipe, witness: "001")
    code, output, receipt = _run(registry)
    assert code == 1 and not output.exists() and receipt["ok"] is False
    assert receipt["refusal"]["code"] == "TRIANGLE_TARGET_REFUSED"
    captures = receipt["checker_captures"]
    assert len(captures) == 2
    assert [capture["certificate"]["finding"] for capture in captures] == ["VERIFIED_ON_TERMS", "REFUSED"]
    assert captures[1]["certificate"]["failed_edges"] == ["BC", "AC"]


def test_registered_complement_preserves_each_edge_on_all_inputs(tmp_path):
    from omega_engine_woland.use_cases.triangle_transport import registered_witness_rewrite

    vectors = json.loads(VECTORS.read_bytes())
    assert vectors["rule_id"] == RULE and vectors["edge_order"] == ["AB", "BC", "AC"]
    assert [row[0] for row in vectors["rows"]] == [format(value, "03b") for value in range(8)]
    for family in ("equality", "twist"):
        registry = _case(tmp_path / family, family, None, checker=Path(__file__).resolve())
        recipe = load_checked_reuse_registry(registry, _sha(registry.read_bytes())).recipes[0]
        for triple, complement, equality_edges, twist_edges in vectors["rows"]:
            returned = registered_witness_rewrite(recipe, triple)
            expected_edges = equality_edges if family == "equality" else twist_edges
            assert returned == complement == "".join(str(1 - int(bit)) for bit in triple)
            for value in (triple, returned):
                a, b, c = value
                assert [a == b, b == c, (a == c) if family == "equality" else (a != c)] == expected_edges


def test_refused_source_prevents_rewrite_and_target_check(tmp_path, monkeypatch):
    registry = _case(tmp_path / "invalid", "equality", "001")
    operations = _observe_operations(monkeypatch)
    code, output, receipt = _run(registry)
    assert code == 1 and not output.exists() and receipt["ok"] is False
    assert receipt["refusal"]["code"] == "TRIANGLE_SOURCE_REFUSED"
    assert [op[:2] for op in operations] == [("check", "001")]
    assert len(receipt["checker_captures"]) == 1
    certificate = receipt["checker_captures"][0]["certificate"]
    assert certificate["finding"] == "REFUSED" and certificate["failed_edges"] == ["BC", "AC"]


def test_empty_twist_has_no_transported_witness(tmp_path, monkeypatch):
    registry = _case(tmp_path / "empty", "twist", None)
    operations = _observe_operations(monkeypatch)
    code, output, receipt = _run(registry)
    assert code == 1 and not output.exists()
    assert receipt["refusal"]["code"] == "NO_TRANSPORTABLE_WITNESS"
    assert [op[:2] for op in operations] == [("check", None)]
    assert receipt["checker_captures"][0]["certificate"]["sections"] == []


def test_unregistered_family_refused_before_dispatch(tmp_path, monkeypatch):
    registry = _case(tmp_path / "unknown", "equality", "000")
    operations = _observe_operations(monkeypatch)
    code, output, receipt = _run(registry, seed="unregistered-family")
    assert code == 1 and receipt["refusal"]["code"] == "REUSE_FAMILY_UNKNOWN"
    assert not output.exists() and operations == []


def test_registered_transport_lookup_refuses_the_stale_policy(tmp_path):
    from omega_engine_operations.domain.rop.result import Err
    from omega_engine_woland.use_cases.checked_ddc_reuse import lookup_checked_ddc_reuse

    registry = _case(tmp_path / "lookup", "equality", "000")
    result = lookup_checked_ddc_reuse(
        registry_path=registry, expected_registry_sha256=_sha(registry.read_bytes()),
        target_seed="equality", target_premises={"family": "equality"}, target_contract_sha256="0" * 64,
        output_path=tmp_path / "never.json", source_check=None, target_check=None, native_support=None,
    )
    assert isinstance(result, Err) and result.error.code == "REUSE_CONTRACT_CHANGED"


def test_triangle_witness_transport_decision_vectors(tmp_path):
    from omega_engine_woland.use_cases.triangle_transport import registered_witness_rewrite

    registry = _case(tmp_path / "terms", "equality", "000", checker=Path(__file__).resolve())
    recipe = load_checked_reuse_registry(registry, _sha(registry.read_bytes())).recipes[0]
    assert registered_witness_rewrite(recipe, "000") == "111"
    for invalid in (None, True, [0, 0, 1], "00", "0000", "0a1"):
        with pytest.raises(ValueError, match="TRIANGLE_WITNESS_INVALID"):
            registered_witness_rewrite(recipe, invalid)
    with pytest.raises(ValueError, match="UNREGISTERED_RECIPE"):
        registered_witness_rewrite({"rule_id": RULE}, "000")


def test_registered_triangle_lookup_runs_both_checks(tmp_path):
    from omega_engine_operations.domain.rop.result import Ok
    from omega_engine_woland.use_cases.checked_ddc_reuse import lookup_checked_ddc_reuse

    registry = _case(tmp_path / "lookup", "equality", "111")
    output = tmp_path / "selected.json"
    calls = []

    def observe_process(candidate, source, policy, checker):
        calls.append(json.loads(candidate.read_bytes())["witness"])
        return checked_reuse_cli.run_triangle_check(candidate, source, policy, checker)

    result = lookup_checked_ddc_reuse(
        registry_path=registry, expected_registry_sha256=_sha(registry.read_bytes()),
        target_seed="equality", target_premises={"family": "equality"},
        target_contract_sha256=_sha((registry.parent / "policy.json").read_bytes()),
        output_path=output, source_check=None, target_check=None, native_support=None, triangle_check=observe_process,
    )
    assert isinstance(result, Ok) and calls == ["111", "000"]
    assert result.value.target_check.candidate_sha256 == _sha(output.read_bytes())


def _vector_registry(tmp_path, vector, prior):
    from dataclasses import asdict

    from omega_engine_pfp.domain.rewriting.finite_dpo import DpoRule, FiniteACSet, Part, rule_digest

    from omega_engine.moscow.operads.skill_operad.ddc_trace_logger import TraceLogger
    from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
    from omega_engine_woland.use_cases.prompt_family_replay import persist_ddc_program

    checker = VECTORS.with_name("vector_predicate_checker.py")
    contract, source = tmp_path / "vector-contract.json", tmp_path / "old-candidate.json"
    contract.write_bytes(_bytes({"predicates": ["sum-zero", "zero-vector"], "dimension": 2}))
    premises = {"dimension": 2}
    source.write_bytes(_bytes({"seed": "sum-zero", "vector": vector, "prior_receipt": prior}))
    trace = TraceLogger("bounded-vector-witness", trace_dir=tmp_path, auto_lifecycle=False)
    for letter, before, after in (("C", "vector", "scope"), ("R", "scope", "sum"),
                                 ("I", "sum", "checked"), ("T", "checked", "retained")):
        trace.record_step(letter, "vector:" + letter, before, after, "Finite two-coordinate control")
    program, binding = persist_ddc_program(
        output_dir=tmp_path / "native", task_key="bounded-sum", trace_path=trace.jsonl_path,
        prompt_text="sum-zero", family_id="test.vector.v1", template_version="v001",
        premises=premises, native_support=DefaultNativeOperationPort(),
    )

    def graph(seed):
        return FiniteACSet((Part("seed", "field", (("key", "seed"), ("json", json.dumps(seed)))),))

    rule = DpoRule("identity_on_vector", graph("sum-zero"), FiniteACSet(), graph("zero-vector"))
    task = {"contract": _file(contract), "premises": premises}
    recipe = {"recipe_id": "vector-seed-transfer", "program_path": str(program),
              "program_binding": binding.model_dump(mode="json"),
              "source_task": {**task, "seed": "sum-zero"}, "target_task": {**task, "seed": "zero-vector"},
              "source_candidate": _file(source), "checker": {"checker_id": "finite-vector-predicate.v1",
                                                            "sources": [_file(checker)]},
              "rule": asdict(rule), "rule_sha256": rule_digest(rule),
              "part_match": {"seed": "seed"}, "link_match": {}, "fuel": 1}
    registry = tmp_path / "vector-registry.json"
    registry.write_bytes(_bytes({"schema_version": "omega.woland.checked-reuse-registry.v1", "recipes": [recipe]}))
    terms = tmp_path / "premises.json"
    terms.write_bytes(_bytes(premises))
    return registry, terms, contract, checker


@pytest.mark.parametrize("index", [0, 1], ids=["sum-zero-collision", "zero-vector-positive"])
def test_old_sum_zero_receipt_cannot_establish_a_zero_vector(tmp_path, index):
    import subprocess

    row = json.loads(VECTORS.read_bytes())["vector_zero_controls"][index]
    vector = row["vector"]
    checker = VECTORS.with_name("vector_predicate_checker.py")
    old = subprocess.run([sys.executable, "-B", str(checker), "prior", json.dumps(vector)],
                         capture_output=True, check=True, timeout=15)
    prior = json.loads(old.stdout)
    assert prior["accepted"] is row["source_holds"] and prior["vector"] == vector and prior["sum"] == 0
    registry, terms, contract, checker = _vector_registry(tmp_path, vector, prior)
    receipt_path, output = tmp_path / "receipt.json", tmp_path / "current.json"
    code = teamwork_cli.main([
        "reuse", "--registry", str(registry), "--registry-sha256", _sha(registry.read_bytes()),
        "--recipe-id", "vector-seed-transfer", "--seed", "zero-vector", "--premises", str(terms),
        "--contract-sha256", _sha(contract.read_bytes()), "--output", str(output), "--receipt", str(receipt_path),
        "--check-command", sys.executable, "-B", str(checker), "{candidate}", "{seed}", "{premises_json}", "{contract}",
    ])
    receipt = json.loads(receipt_path.read_bytes())
    first, second = receipt["checker_captures"]
    assert first["exit_status"] == 0 and first["argv"][4] == "sum-zero" and second["argv"][4] == "zero-vector"
    assert first["argv"][3] != second["argv"][3] and first["stdout_sha256"] != second["stdout_sha256"]
    assert json.loads(output.read_bytes())["prior_receipt"] == prior
    if row["target_holds"]:
        assert code == 0 and receipt["ok"] is True and second["exit_status"] == 0
    else:
        assert code == 1 and receipt["ok"] is False and second["exit_status"] == 1
        assert receipt["refusal"]["code"] == "REUSE_CHECKER_REFUSED"
        refused = json.loads(bytes.fromhex(second["stdout_hex"]))
        assert refused["vector"] == [1, -1] and refused["nonzero_indices"] == [0, 1]
        assert refused["offered_receipt"] == prior and refused["accepted"] is False


def test_transport_reserves_distinct_receipt_before_checking(tmp_path, monkeypatch):
    registry = _case(tmp_path / "names", "equality", "000")
    operations = _observe_operations(monkeypatch)
    code, output, receipt = _run(registry, output_name="same.json", receipt_name="same.json")
    assert code != 0 and not output.exists() and receipt is None and operations == []
    code, output, receipt = _run(registry, receipt_name="missing-parent/out.json")
    assert code != 0 and not output.exists() and receipt is None and operations == []


def test_competing_receipt_writer_cannot_take_a_checked_target(tmp_path, monkeypatch):
    registry = _case(tmp_path / "race", "equality", "000")
    expected_receipt = registry.parent / "receipt.json"
    actual = checked_reuse_cli.run_triangle_check
    locked = []

    def competing(candidate, source, policy, checker):
        try:
            with expected_receipt.open("x") as rival:
                rival.write("another owner")
        except FileExistsError:
            locked.append(True)
        return actual(candidate, source, policy, checker)

    monkeypatch.setattr(checked_reuse_cli, "run_triangle_check", competing)
    code, output, receipt = _run(registry)
    assert code == 0 and receipt["ok"] is True and locked == [True, True]
    assert receipt["result"]["target_check"]["candidate_sha256"] == _sha(output.read_bytes())


def test_positive_receipt_becomes_visible_after_target_install(tmp_path, monkeypatch):
    from omega_engine_woland.use_cases import triangle_transport

    registry = _case(tmp_path / "order", "equality", "000")
    output, receipt = registry.parent / "target.json", registry.parent / "receipt.json"
    link = triangle_transport.os.link
    visible = []

    def inspect_link(source, destination, **kwargs):
        if Path(destination) == output:
            visible.append((output.exists(), json.loads(receipt.read_bytes())["ok"]))
        return link(source, destination, **kwargs)

    monkeypatch.setattr(triangle_transport.os, "link", inspect_link)
    code, target, published = _run(registry)
    assert visible == [(False, False)] and code == 0
    assert published["ok"] is True and published["result"]["target_check"]["candidate_sha256"] == _sha(target.read_bytes())


@pytest.mark.parametrize("rival_target", ["ours", "replace", "overwrite"])
def test_failed_final_receipt_rolls_back_only_our_target(tmp_path, monkeypatch, rival_target):
    import os

    registry = _case(tmp_path / "rollback", "equality", "000")
    output, receipt = registry.parent / "target.json", registry.parent / "receipt.json"
    replace = os.replace
    attempts = []

    def interrupt(source, destination, **kwargs):
        if Path(destination) == receipt and output.exists() and not attempts:
            attempts.append(True)
            if rival_target == "replace":
                output.unlink()
            if rival_target != "ours":
                output.write_bytes(b"separate writer")
            raise PermissionError("injected refusal of final receipt publication")
        return replace(source, destination, **kwargs)

    monkeypatch.setattr(os, "replace", interrupt)
    code, target, refused = _run(registry)
    assert attempts == [True] and code != 0 and refused["ok"] is False
    if rival_target != "ours":
        assert target.read_bytes() == b"separate writer"
    else:
        assert not target.exists()


def test_transport_rejects_recipe_from_other_pinned_registry(tmp_path):
    from omega_engine_woland.use_cases.triangle_transport import apply_triangle_recipe

    first = _case(tmp_path / "first", "equality", "000")
    second = _case(tmp_path / "second", "equality", "111")
    selected = load_checked_reuse_registry(first, _sha(first.read_bytes())).recipes[0]
    with pytest.raises(ValueError, match="UNREGISTERED_RECIPE"):
        apply_triangle_recipe(selected, registry_path=second, expected_registry_sha256=_sha(second.read_bytes()),
                              target_seed="equality", target_premises={"family": "equality"},
                              target_contract_sha256=selected.policy.sha256,
                              output_path=tmp_path / "foreign.json", checker=checked_reuse_cli.run_triangle_check)
    assert not (tmp_path / "foreign.json").exists()



@pytest.mark.parametrize("mode", ["replace", "overwrite"])
def test_receipt_replacement_during_checks_preserves_the_competing_writer(tmp_path, monkeypatch, mode):
    registry = _case(tmp_path / "lost-reservation", "equality", "000")
    receipt = registry.parent / "receipt.json"
    actual = checked_reuse_cli.run_triangle_check

    def compete(candidate, source, policy, checker):
        if Path(candidate).name == "candidate.json" and Path(candidate).parent != registry.parent:
            if mode == "replace":
                receipt.unlink()
            receipt.write_bytes(_bytes({"owner": "competing"}))
        return actual(candidate, source, policy, checker)

    monkeypatch.setattr(checked_reuse_cli, "run_triangle_check", compete)
    code, target, observed = _run(registry)
    assert code != 0 and not target.exists()
    assert observed == {"owner": "competing"}


@pytest.mark.parametrize("mode", ["replace", "overwrite"])
def test_target_change_before_receipt_publication_is_preserved(tmp_path, monkeypatch, mode):
    import os

    registry = _case(tmp_path / "lost-target", "equality", "000")
    output = registry.parent / "target.json"
    install = os.link

    def compete(source, destination, **kwargs):
        install(source, destination, **kwargs)
        if Path(destination) == output:
            if mode == "replace":
                output.unlink()
            output.write_bytes(b"competing target")

    monkeypatch.setattr(os, "link", compete)
    code, target, observed = _run(registry)
    assert code != 0 and observed["ok"] is False
    assert observed["refusal"]["code"] == "REUSE_OUTPUT_CHANGED"
    assert target.read_bytes() == b"competing target"
