"""Targeted tests for OMC DAG intake and obstruction farming apparatus in Woland.

Tests:
  1. Record parsing from diverse OMC jsonl sources (audit reports, PR preflight, subsystem audits).
  2. Four-domain classification (DDC, OEWAS, OEEIS, OEPRMPTCIV).
  3. Obstruction farming into anti-skill candidates.
  4. Surviving invariant extraction into skill candidates.
  5. Domain filtering.
  6. Woland five-file run bundle persistence (novella, DDA, DDC, summary, receipt).
  7. CLI entrypoint execution.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_woland.domain.omc_intake import (
    ObstructionSeverity,
    OmcDomain,
)
from omega_engine_woland.entrypoints.cli import main as woland_cli_main
from omega_engine_woland.entrypoints.intake_omc_dags import main as intake_cli_main
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.omc_dag_intake import OmcDagIntakeService


@pytest.fixture
def sample_omc_dir(tmp_path: Path) -> Path:
    omc_dir = tmp_path / "omc_dags"
    omc_dir.mkdir(parents=True)

    # 1. Clean DDC audit report
    rec1 = {
        "timestamp_utc": "2026-10-01T00:00:00Z",
        "audit_id": "omc_report_discrete_deformation_calculus",
        "target": "omega_engine_atlas/coda_atlas/F004_papers/001_finite_obstruction_calculus/000_witnessed_difference_programme/docs/source_archive/coda_component_packages/discrete_deformation_calculus.md",
        "target_hash": "a" * 64,
        "target_residual_colour": "R-OMC-01",
        "verdict": "GO",
        "audited_files": ["cochains.py", "differential.py"],
        "decisive_blockers": [],
        "prior_reports": [],
        "dual_witness_status": "EXACT_VERIFIED",
        "natural_science_gates": {
            "dimensional_hygiene": "PASS",
            "limit_honesty": "PASS",
            "synthetic_curves_free": "PASS",
            "formal_mechanization": "PASS",
        },
        "code_compliance": {"narrative_prose_free": True},
        "what_survived": [
            "Exact residual claims verified via primal differential and dual witness pairing.",
            "Finite carrier boundary honesty; no unhedged thermodynamic or continuum extrapolations.",
        ],
        "authority_effect": "None",
    }
    (omc_dir / "omc_report_ddc.jsonl").write_text(json.dumps(rec1) + "\n", encoding="utf-8")

    # 2. Blocked paper with synthetic curve & lean sorry blockers
    rec2 = {
        "timestamp_utc": "2026-10-01T00:00:00Z",
        "audit_id": "omc_report_blocked_candidate",
        "target": "omega_engine_atlas/coda_atlas/F004_papers/001_toy/toy_paper.md",
        "target_hash": "b" * 64,
        "verdict": "NO_GO",
        "audited_files": ["generate_figures.py", "Proof.lean"],
        "decisive_blockers": [
            "Synthetic curve detected: generate_figures.py uses max(..., 0.1) clamp hack",
            "Unproven Lean 4 axiom: Proof.lean contains sorry escape token",
        ],
        "dual_witness_status": "PRIMAL_ONLY",
        "natural_science_gates": {
            "synthetic_curves_free": "FAIL",
            "formal_mechanization": "FAIL",
            "limit_honesty": "PASS",
        },
        "what_survived": [],
        "authority_effect": "None",
    }
    (omc_dir / "omc_report_blocked.jsonl").write_text(json.dumps(rec2) + "\n", encoding="utf-8")

    # 3. OEWAS operad workflow record
    rec3 = {
        "timestamp_utc": "2026-10-01T00:00:00Z",
        "audit_id": "omc_report_coloured_operad_workflow",
        "target": "omega_engine/moscow/operads/skill_operad/coloured_operad.py",
        "target_hash": "c" * 64,
        "verdict": "GO",
        "audited_files": ["coloured_operad.py", "ddc_operad_parser.py"],
        "decisive_blockers": [],
        "dual_witness_status": "N_A",
        "natural_science_gates": {"dimensional_hygiene": "PASS"},
        "what_survived": ["Coloured operad morphism composition is associative and planar."],
        "authority_effect": "None",
    }
    (omc_dir / "omc_report_oewas.jsonl").write_text(json.dumps(rec3) + "\n", encoding="utf-8")

    # 4. OEPRMPTCIV PR preflight check
    rec4 = {
        "pr_number": 295,
        "pr_title": "fix(prompt_civ): remediate PR #293 review findings and discharge plan falsifiers",
        "branch": "fix/prompt-civ-review-remediation",
        "head_sha": "d" * 64,
        "base_sha": "e" * 64,
        "verdict": "PREFLIGHT_PASS",
        "checks": {
            "prompt_civ_falsifiers": {"passed": 69, "status": "PASS"},
            "locus_ancestry": "PASS",
            "epistemic_immune_tests": {"passed": 263, "status": "PASS"},
        },
        "authority_effect": "None",
    }
    (omc_dir / "omc_report_pr295.jsonl").write_text(json.dumps(rec4) + "\n", encoding="utf-8")

    return omc_dir


def test_intake_directory_and_domain_classification(sample_omc_dir: Path):
    service = OmcDagIntakeService(native_support=DefaultNativeOperationPort())
    res = service.intake_directory(sample_omc_dir)
    assert res.is_ok
    harvest = res.unwrap()

    assert harvest.total_records == 4
    # All 4 domains should be represented
    assert harvest.records_by_domain["DDC"] >= 2
    assert harvest.records_by_domain["OEWAS"] >= 1
    assert harvest.records_by_domain["OEEIS"] >= 2
    assert harvest.records_by_domain["OEPRMPTCIV"] >= 1


def test_farm_obstructions_and_anti_skills(sample_omc_dir: Path):
    service = OmcDagIntakeService(native_support=DefaultNativeOperationPort())
    res = service.intake_directory(sample_omc_dir)
    harvest = res.unwrap()

    # Blocked record should produce multiple farmed obstructions:
    # 2 blockers + 2 failing gates + 1 primal only dual witness = 5 obstructions
    assert len(harvest.obstructions) == 5

    classes = {obs.failure_class for obs in harvest.obstructions}
    assert "SYNTHETIC_CURVE_HACK" in classes
    assert "UNPROVEN_LEAN_AXIOM" in classes
    assert "UNCERTIFIED_PRIMAL_RESIDUAL" in classes

    # Verify suggested anti-skills
    anti_skills = {obs.suggested_anti_skill for obs in harvest.obstructions}
    assert "anti-synthetic-curve-hack" in anti_skills
    assert "anti-unproven-lean-axiom" in anti_skills
    assert "anti-primal-only-unverified-claim" in anti_skills

    # Blockers must be marked BLOCKER severity
    blocker_severities = [o.severity for o in harvest.obstructions if o.gate == "decisive_blocker"]
    assert all(s == ObstructionSeverity.BLOCKER for s in blocker_severities)


def test_farm_surviving_invariants_into_skills(sample_omc_dir: Path):
    service = OmcDagIntakeService(native_support=DefaultNativeOperationPort())
    res = service.intake_directory(sample_omc_dir)
    harvest = res.unwrap()

    assert len(harvest.surviving_skills) >= 3
    skill_names = {s.suggested_skill_name for s in harvest.surviving_skills}
    assert "governance-carrier-boundary-honesty" in skill_names
    assert "governance-dual-witness-certifier" in skill_names
    assert "governance-exact-dual-witness-verifier" in skill_names


def test_filter_by_domain(sample_omc_dir: Path):
    service = OmcDagIntakeService(native_support=DefaultNativeOperationPort())
    harvest = service.intake_directory(sample_omc_dir).unwrap()

    # Filter to OEWAS
    oewas_harvest = service.filter_by_domain(harvest, OmcDomain.OEWAS)
    assert oewas_harvest.total_records >= 1
    assert all(OmcDomain.OEWAS in s.domains for s in oewas_harvest.surviving_skills)

    # Filter to OEPRMPTCIV
    civ_harvest = service.filter_by_domain(harvest, OmcDomain.OEPRMPTCIV)
    assert civ_harvest.total_records >= 1


def test_persist_woland_harvest_run(sample_omc_dir: Path, tmp_path: Path):
    service = OmcDagIntakeService(native_support=DefaultNativeOperationPort())
    harvest = service.intake_directory(sample_omc_dir).unwrap()

    task_key = "test_woland_omc_harvest_001"
    res = service.persist_woland_harvest_run(
        repo_root=tmp_path,
        harvest=harvest,
        task_key=task_key,
    )
    assert res.is_ok, f"Persistence failed: {res.unwrap_err()}"
    run_dir = res.unwrap()
    assert run_dir.is_dir()

    # Verify canonical five-file bundle.
    novella_p = run_dir / "novella.md"
    dda_p = run_dir / "dda_actions.jsonl"
    ddc_p = run_dir / "ddc.jsonl"
    summary_p = run_dir / "summary.json"
    receipt_p = run_dir / "receipt.json"

    assert novella_p.is_file()
    assert dda_p.is_file()
    assert ddc_p.is_file()
    assert ddc_p.read_bytes() == dda_p.read_bytes()
    assert summary_p.is_file()
    assert receipt_p.is_file()

    # Verify Novella text
    novella_text = novella_p.read_text(encoding="utf-8")
    assert "The Woland Inquest: Ingestion and Obstruction Farming" in novella_text
    assert "Sadovaya 50" in novella_text
    assert "OPEN_RESIDUAL" in novella_text

    # Verify DDA letter tape uses valid DDC letters: E, R, C, I, Λ, D, M, T
    dda_lines = [json.loads(line) for line in dda_p.read_text(encoding="utf-8").splitlines() if line.strip()]
    valid_letters = {"E", "R", "C", "I", "Λ", "Lambda", "D", "M", "T"}
    for step in dda_lines:
        letter = step["payload"].get("letter")
        assert letter in valid_letters, f"Invalid DDC letter: {letter}"

    # Verify Summary
    summary_data = json.loads(summary_p.read_text(encoding="utf-8"))
    assert summary_data["total_records"] == 4
    assert summary_data["total_obstructions"] == 5
    assert summary_data["terminal_verdict"] == "OPEN_RESIDUAL"

    # Verify Receipt
    receipt_data = json.loads(receipt_p.read_text(encoding="utf-8"))
    assert receipt_data["terminal_verdict"] == "OPEN_RESIDUAL"
    assert receipt_data["authority_effect"] == "None"


def test_cli_entrypoint_execution(sample_omc_dir: Path, tmp_path: Path):
    out_json = tmp_path / "harvest_report.json"
    code = intake_cli_main(
        [
            "--input-dir",
            str(sample_omc_dir),
            "--domain",
            "DDC",
            "--out",
            str(out_json),
            "--persist-woland-run",
            "--task-key",
            "test_cli_intake_run",
            "--repo-root",
            str(tmp_path),
            "--verbose",
        ]
    )
    assert code == 0
    assert out_json.is_file()

    harvest_data = json.loads(out_json.read_text(encoding="utf-8"))
    assert harvest_data["schema_version"] == "omega.woland.omc-harvest.v1"


def test_woland_cli_subcommand_dispatch(sample_omc_dir: Path, tmp_path: Path):
    code = woland_cli_main(
        ["intake-omc-dags", "--input-dir", str(sample_omc_dir), "--domain", "ALL", "--repo-root", str(tmp_path)]
    )
    assert code == 0
