"""Checked reuse transports an exact task or explicit query, never a stale pass."""
import copy
import hashlib
import json
from dataclasses import asdict
from pathlib import Path
from types import SimpleNamespace

import pytest
from omega_engine_pfp.domain.rewriting.finite_dpo import DpoRule, FiniteACSet, Part, rule_digest

from omega_engine.moscow.operads.skill_operad.ddc_trace_logger import TraceLogger
from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_woland.domain.checked_reuse import (
    BoundReuseChecker,
    CheckedReuseFallback,
    CheckedReuseResult,
)
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.checked_ddc_reuse import (
    apply_checked_ddc_recipe,
    checker_source_digest,
    lookup_checked_ddc_reuse,
    registered_reuse_roundtrip_witness,
    validate_checked_reuse_dispatch,
    validate_checked_reuse_result,
)
from omega_engine_woland.use_cases.prompt_family_replay import _program_digest, persist_ddc_program

SOURCE = "Define a potato as a homological object."
TARGET = "Define a tomato as a homological object."
REQUIRED = ("coefficient_domain", "object_model", "requested_invariant")


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


@pytest.fixture
def registered(tmp_path, request):
    accepted_case = getattr(request, "param", None) == "accepted"
    premises = ({"coefficient_domain": "Q", "object_model": "single_oriented_edge",
                 "requested_invariant": "unreduced_Betti_0_1"} if accepted_case else
                {name: None for name in REQUIRED})
    contract = tmp_path / "contract.txt"
    contract.write_text("No shape or coefficient domain may be invented. Query explicit missing inputs.", encoding="utf-8")
    candidate = tmp_path / "source.json"
    source_value = ({"seed": SOURCE, "outcome": "ACCEPTED", "boundary": [[-1], [1]],
                     "betti": [1, 0]} if accepted_case else
                    {"seed": SOURCE, "outcome": "QUERY_USER_MORE_INFO",
                     "missing_fields": list(REQUIRED),
                     "question": "Specify the object model, coefficients and invariant."})
    candidate.write_bytes(encoded(source_value))
    source_file = Path(__file__).resolve()
    logger = TraceLogger("explicit-reuse-control", trace_dir=tmp_path, auto_lifecycle=False)
    for letter, before, after in (("C", "seed", "scope"), ("R", "scope", "missing"),
                                 ("I", "missing", "retained"), ("T", "retained", "query")):
        logger.record_step(letter, "control:" + letter, before, after, "Explicit finite test only")
    program_path, binding = persist_ddc_program(output_dir=tmp_path / "native", task_key="source-query-v1",
        trace_path=logger.jsonl_path, prompt_text=SOURCE, family_id="test.explicit-query.v1",
        template_version="v001", premises=premises, native_support=DefaultNativeOperationPort())

    def graph(seed):
        return FiniteACSet((Part("seed", "field", (("key", "seed"), ("json", json.dumps(seed)))),))

    rule = DpoRule("source_target_seed_v1", graph(SOURCE), FiniteACSet(), graph(TARGET))
    file_contract = {"path": str(contract), "sha256": sha(contract.read_bytes())}
    checker = {"checker_id": "independent-query-or-arithmetic-v1",
               "sources": [{"path": str(source_file), "sha256": sha(source_file.read_bytes())}]}
    recipe = {"recipe_id": "source_target_v1", "program_path": str(program_path),
        "program_binding": binding.model_dump(mode="json"),
        "source_task": {"seed": SOURCE, "premises": dict(premises), "contract": file_contract},
        "target_task": {"seed": TARGET, "premises": dict(premises), "contract": file_contract},
        "source_candidate": {"path": str(candidate), "sha256": sha(candidate.read_bytes())},
        "checker": checker, "rule": asdict(rule), "rule_sha256": rule_digest(rule),
        "part_match": {"seed": "seed"}, "link_match": {}, "fuel": 1}
    registry = tmp_path / "registry.json"
    registry.write_bytes(encoded({"schema_version": "omega.woland.checked-reuse-registry.v1", "recipes": [recipe]}))
    callbacks = []

    def check(path, seed, current_premises):
        """Independent test host predicate; this is not a generated model answer."""
        raw = path.read_bytes()
        value = json.loads(raw)
        assert value["seed"] == seed
        missing = tuple(name for name in REQUIRED if current_premises[name] is None)
        if missing:
            assert set(value) == {"seed", "outcome", "missing_fields", "question"}
            assert value["outcome"] == "QUERY_USER_MORE_INFO"
            assert value["missing_fields"] == list(missing)
            assert type(value["question"]) is str and value["question"]
            outcome = "QUERY_USER_MORE_INFO"
        else:
            assert current_premises == {"coefficient_domain": "Q", "object_model": "single_oriented_edge",
                                       "requested_invariant": "unreduced_Betti_0_1"}
            assert set(value) == {"seed", "outcome", "boundary", "betti"}
            assert value["outcome"] == "ACCEPTED"
            assert value["boundary"] == [[-1], [1]]
            assert all(type(item) is int for row in value["boundary"] for item in row)
            rank_d1 = 1 if any(row[0] for row in value["boundary"]) else 0
            assert value["betti"] == [2 - rank_d1, 1 - rank_d1]
            assert all(type(item) is int for item in value["betti"])
            outcome = "ACCEPTED"
        callbacks.append((seed, sha(raw)))
        checker_model = BoundReuseChecker.model_validate_json(json.dumps(checker))
        return {"checker_id": checker_model.checker_id, "accepted": True, "outcome": outcome,
            "missing_fields": list(missing), "candidate_sha256": sha(raw),
            "seed_sha256": sha(seed.encode()), "premises_sha256": _program_digest(current_premises),
            "contract_sha256": file_contract["sha256"],
            "checker_source_sha256": checker_source_digest(checker_model),
            "output_sha256": sha(encoded({"verified": True, "outcome": outcome}))}

    return {"registry_path": registry, "expected_registry_sha256": sha(registry.read_bytes()),
        "recipe_id": recipe["recipe_id"], "target_seed": TARGET, "target_premises": premises,
        "target_contract_sha256": file_contract["sha256"], "output_path": tmp_path / "target.json",
        "source_check": check, "target_check": check, "recipe": recipe, "callbacks": callbacks,
        "contract": contract, "source_candidate": candidate, "program_path": program_path}


def invoke(fixture, **changes):
    keys = ("registry_path", "expected_registry_sha256", "recipe_id", "target_seed", "target_premises",
            "target_contract_sha256", "output_path", "source_check", "target_check")
    return apply_checked_ddc_recipe(**{**{key: fixture[key] for key in keys}, **changes}, native_support=DefaultNativeOperationPort())


def update_registry(fixture, recipe):
    fixture["registry_path"].write_bytes(encoded({"schema_version": "omega.woland.checked-reuse-registry.v1", "recipes": [recipe]}))
    fixture["expected_registry_sha256"] = sha(fixture["registry_path"].read_bytes())


@pytest.mark.parametrize(("kind", "reason"), [
    ("triangle", "CHECKED_REUSE_REGISTRY_PROFILE_MISMATCH"),
    ("missing_seed_recipe", "UNREGISTERED_RECIPE"),
])
def test_start_refuses_legacy_result_whose_registered_recipe_is_unavailable(
    registered, tmp_path, capsys, kind, reason,
):
    import sys

    from omega_engine_woland.entrypoints.teamwork_cli import main
    from omega_engine_woland.tests.swarm.triangle_transport_cases import _case

    result = invoke(registered)
    assert isinstance(result, Ok)
    if kind == "triangle":
        registry = _case(tmp_path / "triangle", "equality", "000")
        document = json.loads(registry.read_bytes())
        document["recipes"][0]["recipe_id"] = result.value.recipe_id
        registry.write_bytes(encoded(document))
    else:
        update_registry(registered, {**registered["recipe"], "recipe_id": "different_recipe"})
        registry = registered["registry_path"]
    registry_digest = sha(registry.read_bytes())
    receipt = tmp_path / "attached.json"
    receipt.write_bytes(encoded({
        "ok": True, "registry_path": str(registry), "registry_sha256": registry_digest,
        "result": {**result.value.model_dump(mode="json"), "registry_sha256": registry_digest},
    }))
    state = tmp_path / "new-state.json"
    premises = tmp_path / "premises.json"
    premises.write_bytes(encoded(registered["target_premises"]))
    status = main(["start", "--historical-v3", "--state", str(state), "--objective", TARGET,
                   "--task-premises", str(premises), "--reuse-receipt", str(receipt),
                   "--reuse-receipt-sha256", sha(receipt.read_bytes()), "--checker-id", "fixture",
                   "--check-command", sys.executable, "-c", "pass"])
    assert status == 2 and json.loads(capsys.readouterr().out)["error"] == reason
    assert not state.exists() and not state.with_suffix(".episodes.sqlite3").exists()


def test_query_transfer_rechecks_both_identities_and_never_solves_missing_premises(registered):
    original = registered["source_candidate"].read_bytes()
    result = invoke(registered)
    assert isinstance(result, Ok)
    value = result.value
    assert value.outcome == "QUERY_USER_MORE_INFO" and value.mathematical_acceptance == "NOT_SOLVED"
    assert value.provider_calls == 0 and value.automatic_default_lookup is False
    assert value.target_check.missing_fields == REQUIRED
    assert [seed for seed, _ in registered["callbacks"]] == [SOURCE, TARGET]
    assert registered["source_candidate"].read_bytes() == original
    target = json.loads(registered["output_path"].read_bytes())
    assert target["seed"] == TARGET and target["missing_fields"] == list(REQUIRED)


@pytest.mark.parametrize("registered", ["accepted"], indirect=True)
def test_explicit_finite_witness_can_be_reused_after_fresh_current_checks(registered):
    result = invoke(registered)
    assert isinstance(result, Ok)
    assert result.value.outcome == "ACCEPTED" and result.value.mathematical_acceptance == "HOST_CHECKED"
    assert result.value.target_check.missing_fields == ()
    assert len(registered["callbacks"]) == 2 and result.value.provider_calls == 0


@pytest.mark.parametrize("change,code", [
    ({"recipe_id": "not_registered"}, "UNREGISTERED_RECIPE"),
    ({"target_seed": TARGET + " silently fill it"}, "REUSE_TARGET_TASK_MISMATCH"),
    ({"target_premises": {**{name: None for name in REQUIRED}, "object_model": "tetrahedron"}}, "REUSE_TARGET_TASK_MISMATCH"),
    ({"target_contract_sha256": "f" * 64}, "REUSE_TARGET_TASK_MISMATCH"),
])
def test_current_task_or_unknown_recipe_refuses_before_checks(registered, change, code):
    result = invoke(registered, **change)
    assert isinstance(result, Err) and result.error.code == code
    assert not registered["callbacks"] and not registered["output_path"].exists()


@pytest.mark.parametrize("field", ["candidate_sha256", "seed_sha256", "premises_sha256",
                                   "contract_sha256", "checker_source_sha256", "checker_id"])
def test_wrong_fresh_checker_binding_refuses(registered, field):
    def forged(path, seed, premises):
        result = registered["source_check"](path, seed, premises)
        result[field] = "wrong-checker" if field == "checker_id" else "f" * 64
        return result
    result = invoke(registered, source_check=forged)
    assert isinstance(result, Err) and result.error.code == "REUSE_CHECK_BINDING_MISMATCH"
    assert not registered["output_path"].exists()


@pytest.mark.parametrize("which", ["contract", "candidate", "registry", "ddc"])
def test_tampered_bound_artifacts_refuse(registered, which):
    paths = {"contract": registered["contract"], "candidate": registered["source_candidate"],
        "registry": registered["registry_path"], "ddc": registered["program_path"] / "ddc.jsonl"}
    path = paths[which]
    path.write_bytes(path.read_bytes() + b" ")
    result = invoke(registered)
    assert isinstance(result, Err)
    assert not registered["output_path"].exists()


def test_same_known_rule_name_does_not_authorize_altered_body(registered):
    recipe = json.loads(encoded(registered["recipe"]))
    recipe["rule"]["right"]["parts"][0]["attrs"][0][1] = json.dumps("not the registered tomato seed")
    update_registry(registered, recipe)
    result = invoke(registered)
    assert isinstance(result, Err) and result.error.code == "REUSE_RULE_SCOPE"


def test_changed_declared_checker_source_is_refused_before_callback(registered, tmp_path):
    recipe = copy.deepcopy(registered["recipe"])
    changed = tmp_path / "changed_checker.py"
    changed.write_text("raise RuntimeError('not the pinned checker')", encoding="utf-8")
    recipe["checker"]["sources"][0]["path"] = str(changed)
    update_registry(registered, recipe)
    result = invoke(registered)
    assert isinstance(result, Err) and result.error.code == "REUSE_SOURCE_CHANGED"
    assert not registered["callbacks"]


def test_duplicate_registry_keys_cannot_hide_another_registration(registered):
    raw = registered["registry_path"].read_bytes()
    raw = raw.replace(b'"recipes":', b'"recipes":[],"recipes":', 1)
    registered["registry_path"].write_bytes(raw)
    result = invoke(registered, expected_registry_sha256=sha(raw))
    assert isinstance(result, Err) and result.error.code == "REUSE_DUPLICATE_KEY"


def test_wrong_source_task_binding_refuses(registered):
    recipe = copy.deepcopy(registered["recipe"])
    recipe["source_task"]["premises"]["object_model"] = "invented tetrahedron"
    update_registry(registered, recipe)
    result = invoke(registered)
    assert isinstance(result, Err) and result.error.code == "REUSE_SOURCE_TASK_MISMATCH"
    assert not registered["callbacks"]


def test_checker_cannot_mutate_candidate_and_report_original_acceptance(registered):
    def mutate(path, seed, premises):
        record = registered["target_check"](path, seed, premises)
        path.write_bytes(path.read_bytes() + b" ")
        return record
    result = invoke(registered, target_check=mutate)
    assert isinstance(result, Err) and result.error.code == "REUSE_CANDIDATE_CHANGED_DURING_CHECK"
    assert registered["output_path"].exists()


def test_existing_output_is_preserved(registered):
    registered["output_path"].write_bytes(b"owned historical candidate")
    result = invoke(registered)
    assert isinstance(result, Err)
    assert registered["output_path"].read_bytes() == b"owned historical candidate"


def test_plain_bool_is_not_checker_evidence(registered):
    result = invoke(registered, source_check=lambda *_: True)
    assert isinstance(result, Err) and result.error.code == "REUSE_CHECK_RECORD_REQUIRED"


def test_missing_fields_are_required_and_bound_to_current_query(registered):
    def malformed(path, seed, premises):
        record = registered["source_check"](path, seed, premises)
        record["missing_fields"] = ["a_fabricated_missing_field"]
        return record
    result = invoke(registered, source_check=malformed)
    assert isinstance(result, Err) and result.error.code == "REUSE_QUERY_BINDING_MISMATCH"


def test_registered_inverse_control_restores_canonical_bytes_and_preserves_source(registered):
    result = invoke(registered)
    assert isinstance(result, Ok)
    before = registered["source_candidate"].read_bytes()
    witness = registered_reuse_roundtrip_witness(registry_path=registered["registry_path"],
        expected_registry_sha256=registered["expected_registry_sha256"],
        recipe_id=registered["recipe_id"], result=result.value, native_support=DefaultNativeOperationPort())
    native = witness["native_intergate_witness"]
    assert native["canonical_before_hex"] == native["canonical_after_hex"] == before.hex()
    assert native["sandbox_before_hex"] == native["sandbox_restored_hex"]
    assert witness["forward_rule"]["rule_id"] != witness["inverse_control_rule"]["rule_id"]
    assert witness["provider_calls"] == 0 and native["declared_authority_effect"] == "None"
    assert registered["source_candidate"].read_bytes() == before


def test_dispatch_validation_reproduces_exact_snapshot_without_new_callbacks(registered):
    result = invoke(registered)
    assert isinstance(result, Ok)
    callback_count = len(registered["callbacks"])
    checked, snapshot = validate_checked_reuse_result(registry_path=registered["registry_path"],
        expected_registry_sha256=registered["expected_registry_sha256"], result=result.value, native_support=DefaultNativeOperationPort())
    assert snapshot == registered["output_path"].read_bytes()
    assert checked.outcome == "QUERY_USER_MORE_INFO" and checked.mathematical_acceptance == "NOT_SOLVED"
    assert len(registered["callbacks"]) == callback_count


@pytest.mark.parametrize("mutation", [None, "registry", "objective", "premises", "candidate"])
def test_shared_dispatch_guard_covers_ide_and_remote_current_task(registered, mutation):
    result = invoke(registered)
    assert isinstance(result, Ok)
    brief = SimpleNamespace(checked_reuse_registry=SimpleNamespace(
        path=str(registered["registry_path"]), sha256=registered["expected_registry_sha256"]),
        checked_reuse_result=result.value,
        checked_reuse_candidate=registered["output_path"].read_text(encoding="utf-8"),
        task_premises=copy.deepcopy(registered["target_premises"]))
    action = SimpleNamespace(brief=brief, objective=TARGET)
    callbacks = len(registered["callbacks"])
    if mutation == "registry":
        brief.checked_reuse_registry.path += ".unregistered"
    elif mutation == "objective":
        action.objective = SOURCE
    elif mutation == "premises":
        brief.task_premises["object_model"] = "silently invented tetrahedron"
    elif mutation == "candidate":
        brief.checked_reuse_candidate += " "
    if mutation:
        with pytest.raises((ValueError, OSError)):
            validate_checked_reuse_dispatch(action, native_support=DefaultNativeOperationPort())
    else:
        validate_checked_reuse_dispatch(action, native_support=DefaultNativeOperationPort())
    assert len(registered["callbacks"]) == callbacks


@pytest.mark.parametrize("change,code", [
    ("coherent_target_change", "REUSE_RESULT_BINDING_MISMATCH"),
    ("boolean_fuel", "REUSE_OPERATION_MISMATCH"),
    ("borrowed_math_acceptance", "REUSE_OUTCOME_CHANGED"),
    ("checker_binding", "REUSE_CHECK_BINDING_MISMATCH"),
])
def test_dispatch_validation_refuses_coherent_or_stale_result_claims(registered, change, code):
    result = invoke(registered)
    assert isinstance(result, Ok)
    value = result.value
    if change == "coherent_target_change":
        candidate = json.loads(registered["output_path"].read_bytes())
        candidate["question"] = "Silently use a tetrahedron."
        raw = encoded(candidate)
        registered["output_path"].write_bytes(raw)
        value = value.model_copy(update={"target_candidate_sha256": sha(raw),
            "target_check": value.target_check.model_copy(update={"candidate_sha256": sha(raw)})})
    elif change == "boolean_fuel":
        value = value.model_copy(update={"operation": {**value.operation, "fuel": True}})
    elif change == "borrowed_math_acceptance":
        value = value.model_copy(update={"mathematical_acceptance": "HOST_CHECKED"})
    else:
        value = value.model_copy(update={"target_check": value.target_check.model_copy(
            update={"premises_sha256": "f" * 64})})
    with pytest.raises(ValueError, match=code):
        validate_checked_reuse_result(registry_path=registered["registry_path"],
            expected_registry_sha256=registered["expected_registry_sha256"], result=value, native_support=DefaultNativeOperationPort())


def invoke_lookup(fixture, **changes):
    keys = (
        "registry_path",
        "expected_registry_sha256",
        "target_seed",
        "target_premises",
        "target_contract_sha256",
        "output_path",
        "source_check",
        "target_check",
    )
    return lookup_checked_ddc_reuse(
        **{**{key: fixture[key] for key in keys}, **changes},
        native_support=DefaultNativeOperationPort(),
    )


@pytest.mark.parametrize("registered", ["accepted"], indirect=True)
def test_automatic_lookup_finds_supported_candidate_and_runs_fresh_checks(registered):
    result = invoke_lookup(registered)
    assert isinstance(result, Ok)
    assert isinstance(result.value, CheckedReuseResult)
    assert result.value.recipe_id == registered["recipe_id"]
    assert result.value.outcome == "ACCEPTED" and result.value.mathematical_acceptance == "HOST_CHECKED"
    assert [seed for seed, _ in registered["callbacks"]] == [SOURCE, TARGET]


def test_automatic_lookup_refuses_stale_premises_and_changed_contract(registered):
    stale_premises = {**registered["target_premises"], "object_model": "stale_tetrahedron"}
    stale = invoke_lookup(registered, target_premises=stale_premises)
    assert isinstance(stale, Err) and stale.error.code == "REUSE_STALE_PREMISES"
    assert not registered["callbacks"] and not registered["output_path"].exists()

    changed_contract = invoke_lookup(registered, target_contract_sha256="f" * 64)
    assert isinstance(changed_contract, Err) and changed_contract.error.code == "REUSE_CONTRACT_CHANGED"
    assert not registered["callbacks"] and not registered["output_path"].exists()


def test_automatic_lookup_returns_typed_fallback_when_no_recipe_matches(registered):
    unseen = "Define an eggplant as a homological object."
    result = invoke_lookup(registered, target_seed=unseen)
    assert isinstance(result, Ok)
    fallback = result.value
    assert isinstance(fallback, CheckedReuseFallback)
    assert fallback.outcome == "NO_REGISTERED_REUSE_MATCH"
    assert fallback.fallback_action == "QUERY_USER_MORE_INFO"
    assert fallback.missing_fields == REQUIRED
    assert fallback.target_seed == unseen
    assert fallback.checked_recipe_ids == (registered["recipe_id"],)
    assert not registered["callbacks"] and not registered["output_path"].exists()

