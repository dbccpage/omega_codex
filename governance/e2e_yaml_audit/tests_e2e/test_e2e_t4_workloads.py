"""Tier 4 E2E tests: 6 real-world end-to-end workload scenarios (T4-01..T4-06)."""

from __future__ import annotations

import ast
import importlib.util
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

import lizard
import mccabe
import pytest
from audit_lib.dag_validators import (
    EXPECTED_DAG_COUNTS,
    validate_dag_audit_manifest,
    validate_dag_master_extract,
)
from audit_lib.governance_validators import (
    validate_companion_document,
    verify_domain_yamls_in_code,
    verify_source_governance,
)
from audit_lib.inventory_validators import (
    EXPECTED_CODE_DIR_COUNT,
    EXPECTED_CODE_FILE_COUNT,
    validate_inventory_enumeration,
)
from audit_lib.yaml_fastload import sha256_file
from tests_e2e.conftest import (
    expected_lean_record_rel,
    expected_rust_record_rel,
    require_deliverable,
)


@pytest.mark.tier4
def test_t4_01_full_code_inventory_reconciliation_and_lizard_replay(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    code_walk: tuple[list[str], int],
    code_git_files: list[str],
) -> None:
    doc = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    actual_files, actual_dirs = code_walk
    assert actual_files == sorted(p[len("code/") :] for p in code_git_files)
    assert validate_inventory_enumeration(
        doc,
        actual_files,
        actual_dirs,
        expected_file_count=EXPECTED_CODE_FILE_COUNT,
        expected_dir_count=EXPECTED_CODE_DIR_COUNT,
    ) == []

    # Stratified live replay of lizard & mccabe on representative code/ files
    sample_rs = "rust/src/qed/src/fqcd/strong_coupling_area_law.rs"
    liz_rs = lizard.analyze_file(str(repo_root / "code" / sample_rs))
    assert code_inventory_index[sample_rs]["complexity"]["max_ccn"] >= max(
        f.cyclomatic_complexity for f in liz_rs.function_list
    )

    sample_py = "rust/src/core/contracts/src/enforcement_generate_macros.py"
    py_src = (repo_root / "code" / sample_py).read_text(encoding="utf-8")
    visitor = mccabe.PathGraphingAstVisitor()
    visitor.preorder(ast.parse(py_src), visitor)
    live_mc_max = max(g.complexity() for g in visitor.graphs.values())
    assert code_inventory_index[sample_py]["complexity"]["max_ccn"] >= live_mc_max

    dom_count, dom_errs = verify_domain_yamls_in_code(repo_root)
    assert dom_count == 569 and dom_errs == []


@pytest.mark.tier4
def test_t4_02_rust_governance_cli_verify_scores_and_isolated_index_db(
    repo_root: Path,
    tmp_path: Path,
) -> None:
    verify_proc = subprocess.run(
        [sys.executable, str(repo_root / "governance/rust/make_contract.py"), "verify-scores", "--strict"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
    )
    payload = json.loads(verify_proc.stdout)
    assert verify_proc.returncode == 0, f"make_contract.py verify-scores --strict failed: {payload}"
    assert payload["status"] == "PASS"
    assert payload["checked_records"] >= 4702
    assert payload["conflicts"] == 0
    assert payload["schema_or_integrity_errors"] == 0
    assert payload["stale_binding_or_path_warnings"] == 0

    db_path = tmp_path / "rust_gov_isolated.sqlite3"
    idx_script = str(repo_root / "governance/rust/index_records.py")
    build_proc = subprocess.run(
        [sys.executable, idx_script, "--root", str(repo_root), "--db", str(db_path), "build"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=True,
    )
    build_res = json.loads(build_proc.stdout)
    assert build_res["indexed_records"] >= 4702 + 573
    assert build_res["indexed_sources"] == 4694

    gaps_proc = subprocess.run(
        [sys.executable, idx_script, "--root", str(repo_root), "--db", str(db_path), "gaps", "--only-stale"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=True,
    )
    gaps_res = json.loads(gaps_proc.stdout)
    assert gaps_res["total_matching_gaps"] == 0, f"Stale gaps remain in index DB: {gaps_res}"


@pytest.mark.tier4
def test_t4_03_lean4_history_preservation_and_case_parity_replay(
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
    gov_policy: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    sibling_set = set(lean_corpus["git_lean_all"])
    sha_by_rel = lean_corpus["sha_by_rel"]
    by_rel = lean_records_loaded["by_rel"]
    assert len(sha_by_rel) == 2042

    # Confirm StrongCouplingAreaLaw Git-cased record keeps full multi-entry history and passes
    fqcd_src = "fm/lean/Math/FQCD/StrongCouplingAreaLaw.lean"
    fqcd_rec = expected_lean_record_rel(fqcd_src, sibling_set)
    assert fqcd_rec == "governance/lean4/FQCD/StrongCouplingAreaLaw.contract.score.yaml"
    assert fqcd_rec in by_rel
    fqcd_doc = by_rel[fqcd_rec]
    assert len(fqcd_doc["contract_history"]) >= 4 and len(fqcd_doc["scoring_history"]) >= 4
    assert (
        validate_companion_document(
            fqcd_doc,
            fqcd_rec,
            require_json_raw_utf8=True,
            require_tail_pointers=True,
            source_rel=fqcd_src,
        )
        == []
    )

    # Check the placed Lean corpus resolves cleanly
    failures: list[str] = []
    for src, src_sha in sorted(sha_by_rel.items()):
        rec_rel = expected_lean_record_rel(src, sibling_set)
        doc = by_rel.get(rec_rel)
        outcome, errs = verify_source_governance(
            src, src_sha, "Lean 4", doc, rec_rel, gov_policy, gov_baseline
        )
        if outcome == "Fail":
            failures.extend(errs)
    assert failures == [], f"Lean4 end-to-end failures ({len(failures)}): {failures[:10]}"


@pytest.mark.tier4
def test_t4_04_dag_step_minus2_and_checks_g09_invariants_replay(
    repo_root: Path,
    dag_audit_manifest_loaded: tuple[dict[str, Any] | None, str | None],
    dag_master_extract_loaded: tuple[dict[str, Any] | None, str | None],
    dag_sources: dict[str, Any],
) -> None:
    manifest = require_deliverable(
        dag_audit_manifest_loaded,
        "dag_audit_manifest.yaml",
        repo_root / "dag_audit_manifest.yaml",
    )
    extract = require_deliverable(
        dag_master_extract_loaded,
        "dag_master_extract.yaml",
        repo_root / "dag_master_extract.yaml",
    )
    assert validate_dag_audit_manifest(manifest, dag_sources["non_deriv_files"]) == []
    assert (
        validate_dag_master_extract(
            extract,
            dag_sources["dag_json"],
            dag_sources["spine_json"],
            dag_sources["wdp_json"],
            dag_sources["layout_rows"],
        )
        == []
    )

    # Recompute checks_g09::test_dag_scope_counts invariants against dag/derivation_dag.json + dag/README.md
    dag_json = dag_sources["dag_json"]
    nodes = dag_json["nodes"]
    edges = dag_json["edges"]
    lean_inv = dag_json["lean_inventory"]
    assert len(nodes) == EXPECTED_DAG_COUNTS["nodes"]
    assert len(edges) == EXPECTED_DAG_COUNTS["edges"]
    assert len(lean_inv) == EXPECTED_DAG_COUNTS["lean_modules"]
    assert sum(int(m.get("theorems_checked", 0)) for m in lean_inv) == EXPECTED_DAG_COUNTS["lean_theorems"]

    readme_text = (repo_root / "dag/README.md").read_text(encoding="utf-8")
    m = re.search(r"(?<!\d)4,?796(?!\d)", readme_text)
    assert m is not None, "dag/README.md missing 4796 node figure"

    # Verify checks_g09/tests/support/lggr_custody.rs include_str! target exists on disk
    custody_rs = (repo_root / "code/rust/checks/checks_g09/tests/support/lggr_custody.rs").read_text(
        encoding="utf-8"
    )
    assert "dag/derivation_layout.tsv" in custody_rs
    assert (repo_root / "dag/derivation_layout.tsv").is_file()


@pytest.mark.tier4
def test_t4_05_cross_corpus_provenance_vertical_slice(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    dag_master_extract_loaded: tuple[dict[str, Any] | None, str | None],
    rust_records_loaded: dict[str, Any],
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    require_deliverable(dag_master_extract_loaded, "dag_master_extract.yaml", repo_root / "dag_master_extract.yaml")

    sibling_set = set(lean_corpus["git_lean_all"])
    lean_src = "fm/lean/Math/FQCD/StrongCouplingAreaLaw.lean"
    lean_rec = expected_lean_record_rel(lean_src, sibling_set)
    assert lean_rec in lean_records_loaded["by_rel"]

    for rust_rel in (
        "rust/src/auth_incompleteness/carrier_candidates.rs",
        "rust/src/governance/src/policy.rs",
    ):
        assert rust_rel in code_inventory_index
        full_src = f"code/{rust_rel}"
        assert full_src in rust_records_loaded["by_source"]
        rec_rel, doc = rust_records_loaded["by_source"][full_src]
        assert rec_rel == expected_rust_record_rel(full_src)
        live_sha = sha256_file(repo_root / full_src)
        assert doc["contract"]["artifact"]["sha256"] == live_sha


@pytest.mark.tier4
def test_t4_06_test_isolation_and_silent_skip_meta_audit(repo_root: Path) -> None:
    suite_root = repo_root / "governance/e2e_yaml_audit"
    forbidden_shadow_names = {"yaml.py", "json.py", "code.py", "ast.py", "os.py", "sys.py", "pytest.py", "re.py"}

    for py_file in sorted(suite_root.rglob("*.py")):
        assert py_file.name not in forbidden_shadow_names, f"Shadowing module filename: {py_file}"
        src = py_file.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_file))

        # Check zero sys.path mutations
        for node in ast.walk(tree):
            if (
                isinstance(node, ast.Attribute)
                and isinstance(node.value, ast.Attribute)
                and isinstance(node.value.value, ast.Name)
                and node.value.value.id == "sys"
                and node.value.attr == "path"
            ):
                raise AssertionError(f"sys.path hack found in {py_file}:L{node.lineno}")
            if (
                isinstance(node, ast.Call)
                and isinstance(node.func, ast.Attribute)
                and isinstance(node.func.value, ast.Name)
                and node.func.value.id == "pytest"
                and node.func.attr in ("skip", "xfail")
            ):
                raise AssertionError(f"Silent skip/xfail call in {py_file}:L{node.lineno}")

        # Zero bare early `return` in test functions (including nested and async test functions)
        if py_file.parent.name in ("tests_e2e", "selftests") and py_file.name.startswith("test_"):
            for fn in ast.walk(tree):
                if isinstance(fn, (ast.FunctionDef, ast.AsyncFunctionDef)) and fn.name.startswith("test_"):
                    for sub in ast.walk(fn):
                        if isinstance(sub, ast.Return) and sub.value is None:
                            raise AssertionError(f"Bare early return in {py_file}:{fn.name}:L{sub.lineno}")

        # Zero `assert` statements in audit_lib runtime validators
        if py_file.parent.name == "audit_lib":
            for node in ast.walk(tree):
                assert not isinstance(node, ast.Assert), (
                    f"Forbidden runtime assert in {py_file}:L{node.lineno}"
                )

    # Load and run applicable checks from check_test_isolation.py without sys.path hacks
    iso_script = repo_root / ".agents/skills/governance-test-isolation/scripts/check_test_isolation.py"
    spec = importlib.util.spec_from_file_location("check_test_isolation", iso_script)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    scratch_dir = repo_root / "scratch"
    scratch_preexisted = scratch_dir.exists()
    try:
        violations = (
            mod.check_basetemp_safety(repo_root)
            + mod.check_rust_tests_exclusivity(repo_root)
            + mod.check_rust_core_crate_test_hermeticity(repo_root)
        )
    finally:
        if not scratch_preexisted and scratch_dir.is_dir() and not any(scratch_dir.iterdir()):
            scratch_dir.rmdir()
    assert violations == [], f"Test isolation violations: {violations}"
