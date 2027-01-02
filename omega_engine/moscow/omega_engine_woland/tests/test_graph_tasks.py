"""Meaning, permissions, exact native graph search and explicit residuals."""

from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

from omega_engine_pfp.ffi import RustSymbolGameHost
from omega_engine_woland.domain.evidence import CheckerVerdict
from omega_engine_woland.domain.graph_task import (
    GraphObserverV1,
    GraphPatchV1,
    GraphTaskV1,
    read_json,
)
from omega_engine_woland.domain.intelligence_mining import canonical_bytes
from omega_engine_woland.infrastructure.graph_adapter import (
    GraphCandidateChecker,
    NativeGraphEvaluator,
)
from omega_engine_woland.infrastructure.graph_persistence import GraphRunPersistence
from omega_engine_woland.runtime import build_graph_service
from omega_engine_woland.use_cases.run_graph import RunGraphTask

FIXTURE = Path(__file__).resolve().parents[1] / "_fixtures" / "graph" / "triangle_repair.json"


def task():
    return GraphTaskV1.from_bytes(FIXTURE.read_bytes())


def test_task_roundtrip_binds_interpretation_permissions_weights_and_observers():
    declared = task()
    assert GraphTaskV1.from_bytes(declared.to_bytes()) == declared
    for changed in (
        replace(declared, interpretation="different meaning"),
        replace(declared, protected_edges=()),
        replace(declared, edit_weights=(Fraction(2), Fraction(1), Fraction(1))),
        replace(declared, observers=()),
        replace(declared, max_candidates=1),
    ):
        assert changed.task_ref != declared.task_ref


@pytest.mark.parametrize("value", [1.0, True, "1/1", "NaN", " 1 "])
def test_noncanonical_coefficients_refused(value):
    payload = task().to_dict()
    payload["omega"][0] = value
    with pytest.raises((ValueError, TypeError)):
        GraphTaskV1.from_bytes(canonical_bytes(payload))


def test_duplicates_and_missing_unchanged_graph_refused():
    with pytest.raises(ValueError, match="duplicate"):
        GraphTaskV1.from_bytes(b'{"schema_version":1,"schema_version":2}')
    with pytest.raises(ValueError, match="unchanged"):
        replace(task(), repair_catalog=(GraphPatchV1((("AC", Fraction(2)),)),))
    with pytest.raises(ValueError, match="positive"):
        replace(task(), edit_weights=(Fraction(0), Fraction(1), Fraction(1)))


@pytest.mark.parametrize(
    "extra", ["carrier", "interpretation", "protected_edges", "repair_catalog"]
)
def test_candidate_cannot_drop_constraint_or_substitute_easier_task(extra):
    declared = task()
    payload = read_json(declared.candidate_bytes(declared.repair_catalog[1]))
    payload[extra] = []
    check = GraphCandidateChecker().check(declared, canonical_bytes(payload))
    assert check.verdict is CheckerVerdict.REJECTED


def test_protected_edit_rejected_even_when_zero_graph_is_in_catalog(tmp_path):
    declared = replace(
        task(), repair_catalog=(GraphPatchV1(), GraphPatchV1((("AB", Fraction(0)),)))
    )
    raw = declared.candidate_bytes(declared.repair_catalog[1])  # [0,1,1] would have Phi1=0.
    checker = GraphCandidateChecker()
    check = checker.check(declared, raw)
    assert check.verdict is CheckerVerdict.REJECTED
    assert "PROTECTED_EDGE_CHANGED" in check.reason
    result = (
        RunGraphTask(
            checker=checker,
            evaluator=NativeGraphEvaluator(),
            persistence=GraphRunPersistence(tmp_path),
        )
        .execute(declared, "repair")
        .unwrap()
        .result
    )
    assert result.search_complete and not result.optimality_certified
    assert result.selected_candidate_ref is None
    assert not result.evaluations[1].native_evidence_bytes


def test_integrated_demo_native_certificates_cost_and_original_retained(tmp_path):
    run = build_graph_service(tmp_path, fixture_mode=True).run_graph(task(), "repair").unwrap()
    result = run.result
    assert result.original.measurement.phi1 == 1
    assert result.original.measurement.gamma2 == 0
    repair = next(
        row for row in result.evaluations if row.candidate_ref == result.selected_candidate_ref
    )
    assert repair.measurement.is_exact_joint_zero()
    assert repair.edit_cost == 1 and repair.observer_sound is True
    assert result.search_complete and result.optimality_certified
    assert result.original.candidate_bytes != repair.candidate_bytes
    assert {p.name for p in Path(run.directory).iterdir()} == {
        "receipt.json",
        "summary.json",
        "dda_actions.jsonl",
        "ddc.jsonl",
        "novella.md",
        "uts.jsonl",
    }
    metrics = read_json(result.metrics_bytes)
    assert metrics["valid_proposals"] == 1
    assert metrics["native_valid_challenges"] == 1
    assert metrics["checker_calls"] == 2 and metrics["checker_elapsed_ns"] > 0
    harvest = read_json(result.harvest_bytes)
    assert {c["kind"] for c in harvest["candidates"]} == {"SKILL", "ANTIBODY"}
    assert all(
        c["status"] == "CANDIDATE" and c["AuthorityEffect"] == "None" for c in harvest["candidates"]
    )


def test_native_exact_weight_and_canonical_tie_break(tmp_path):
    declared = replace(
        task(),
        protected_edges=("BC",),
        edit_weights=(Fraction(1, 3),) * 3,
        repair_catalog=(
            GraphPatchV1(),
            GraphPatchV1((("AC", Fraction(2)),)),
            GraphPatchV1((("AB", Fraction(0)),)),
        ),
    )
    result = build_graph_service(tmp_path).run_graph(declared, "repair").unwrap().result
    repairs = [item for item in result.evaluations if item.verified_repair]
    assert len(repairs) == 2 and all(item.edit_cost == Fraction(1, 3) for item in repairs)
    assert result.selected_candidate_ref == min(item.candidate_ref for item in repairs)


@pytest.mark.parametrize("budget", [0, 1])
def test_budget_exhaustion_retains_diagnosis_without_optimality(tmp_path, budget):
    result = (
        build_graph_service(tmp_path)
        .run_graph(replace(task(), max_candidates=budget), "repair")
        .unwrap()
        .result
    )
    assert result.original.measurement.phi1 == 1
    assert result.search_status == "BUDGET_EXHAUSTED"
    assert not result.search_complete and not result.optimality_certified
    assert result.selected_candidate_ref is None


def test_budget_exhaustion_can_retain_verified_repair_without_optimality(tmp_path):
    declared = replace(
        task(),
        max_candidates=2,
        repair_catalog=(*task().repair_catalog, GraphPatchV1((("AC", Fraction(3)),))),
    )
    result = (
        build_graph_service(tmp_path, fixture_mode=True)
        .run_graph(declared, "repair")
        .unwrap()
        .result
    )
    assert result.selected_candidate_ref is not None
    assert result.search_status == "BUDGET_EXHAUSTED"
    assert not result.search_complete and not result.optimality_certified


@pytest.mark.parametrize(
    "observers",
    [
        (),
        (GraphObserverV1("partial", ("AB", "AC")),),
        (GraphObserverV1("twice_a", ("AB",)), GraphObserverV1("twice_b", ("AB",))),
    ],
)
def test_incomplete_observers_return_native_blind_spot_without_verified_repair(tmp_path, observers):
    result = (
        build_graph_service(tmp_path)
        .run_graph(replace(task(), observers=observers), "repair")
        .unwrap()
        .result
    )
    zero = next(item for item in result.evaluations if item.measurement.is_exact_joint_zero())
    receipt = read_json(zero.native_evidence_bytes)["evaluation"]["result"]
    assert zero.observer_sound is False and not zero.verified_repair
    coverage = receipt["observer_coverage"]
    assert coverage["d_rank"] == 3 and coverage["qd_rank"] < 3
    assert len(coverage["witness"]) == 3 and any(v != "0" for v in coverage["witness"])
    assert result.selected_candidate_ref is None
    assert read_json(result.harvest_bytes)["candidates"] == []


def test_no_permissions_only_diagnoses(tmp_path):
    result = (
        build_graph_service(tmp_path, fixture_mode=True)
        .run_graph(replace(task(), repair_catalog=(GraphPatchV1(),)), "repair")
        .unwrap()
        .result
    )
    assert result.search_status == "PERMISSIONS_MISSING" and result.evaluations == ()
    assert result.original.measurement.phi1 == 1
    assert result.selected_candidate_ref is None and not result.optimality_certified


@pytest.mark.parametrize("missing", ["checker", "evaluator"])
def test_missing_verifier_never_completes_verified_search(tmp_path, missing):
    result = (
        RunGraphTask(
            checker=None if missing == "checker" else GraphCandidateChecker(),
            evaluator=None if missing == "evaluator" else NativeGraphEvaluator(),
            persistence=GraphRunPersistence(tmp_path),
        )
        .execute(task(), "repair")
        .unwrap()
        .result
    )
    assert result.selected_candidate_ref is None
    assert not result.search_complete and not result.optimality_certified
    assert not result.original.native_evidence_bytes


def test_host_missing_persists_explicit_measurement_residual(tmp_path):
    result = (
        build_graph_service(tmp_path, host=RustSymbolGameHost(tmp_path / "missing.exe"))
        .run_graph(task(), "repair")
        .unwrap()
        .result
    )
    assert result.original.measurement is None
    assert not result.original.native_evidence_bytes
    assert result.search_status == "VERIFICATION_INCOMPLETE"
    assert not result.optimality_certified
