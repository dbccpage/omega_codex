"""Tier 3 E2E tests: 12 cross-feature pairwise combinatorial integration tests (T3-01..T3-12)."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
from audit_lib.claim_hygiene import find_forbidden_phrases
from audit_lib.dag_validators import (
    PROTECTED_DAG_LIVE_FILES,
    validate_dag_protected_files_intact,
)
from audit_lib.governance_validators import (
    _current_history_entry,
    find_stray_score_yamls,
    verify_domain_yamls_in_code,
    verify_lean_doc_yamls,
)
from audit_lib.inventory_validators import CODE_EXTENSIONS
from audit_lib.repo_discovery import (
    count_python_test_defs,
    count_rust_test_attrs,
    discover_dag_non_derivations,
)
from audit_lib.yaml_fastload import parse_structured_text
from tests_e2e.conftest import expected_lean_record_rel, require_deliverable


@pytest.mark.tier3
def test_t3_01_f1_x_f6_inventory_rust_py_match_governance_records(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    rust_records_loaded: dict[str, Any],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    inv_code = {
        f"code/{rel}"
        for rel, entry in code_inventory_index.items()
        if entry.get("extension") in CODE_EXTENSIONS
    }
    assert len(inv_code) == 4702
    gov_code = {
        src for src in rust_records_loaded["by_source"] if src.endswith((".rs", ".py"))
    }
    missing = sorted(inv_code - gov_code)
    extra = sorted(gov_code - inv_code)
    assert missing == [] and extra == [], f"F1xF6 mismatch: missing={missing[:5]} extra={extra[:5]}"


@pytest.mark.tier3
def test_t3_02_f1_x_f2_extension_and_summary_hygiene_aligned(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    bad: list[str] = []
    for rel, entry in code_inventory_index.items():
        summary = str(entry.get("role_summary", ""))
        if not (1 <= len(summary.strip()) <= 200) or find_forbidden_phrases(summary):
            bad.append(f"{rel}: summary violation")
        if entry.get("extension") in (".blob", ".lock") and "rust crate" in summary.lower():
            bad.append(f"{rel}: binary/lock mislabeled as Rust crate")
    assert bad == [], f"F1xF2 errors: {bad[:10]}"


@pytest.mark.tier3
def test_t3_03_f1_x_f3_test_directory_files_attributed_consistently(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    zero_or_undercounted: list[str] = []
    for rel, entry in code_inventory_index.items():
        if entry["extension"] == ".rs":
            text = (repo_root / "code" / rel).read_text(encoding="utf-8")
            live_tests = count_rust_test_attrs(text)["active_test_attrs"]
            if live_tests > 0 and sum(entry["tests"].values()) < live_tests:
                zero_or_undercounted.append(
                    f"{rel}: live_#[test]={live_tests}, recorded={entry['tests']}"
                )
        elif "/tests/" in f"/{rel}" and entry["extension"] == ".py":
            text = (repo_root / "code" / rel).read_text(encoding="utf-8")
            live_py = count_python_test_defs(text)
            if live_py > 0 and sum(entry["tests"].values()) < live_py:
                zero_or_undercounted.append(
                    f"{rel}: live_py_tests={live_py}, recorded={entry['tests']}"
                )
    assert zero_or_undercounted == [], (
        f"Source/test files with live tests dropped or undercounted: {zero_or_undercounted[:10]}"
    )


@pytest.mark.tier3
def test_t3_04_f1_x_f4_complexity_scope_matches_extension_class(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    for rel, entry in code_inventory_index.items():
        comp = entry.get("complexity")
        if entry["extension"] in CODE_EXTENSIONS:
            assert isinstance(comp, dict) and isinstance(comp.get("methods"), list), (
                f"{rel}: code extension missing complexity dict/methods"
            )
        else:
            assert comp is None, (
                f"{rel}: non-code extension {entry['extension']!r} must have complexity=None, got {comp}"
            )


@pytest.mark.tier3
def test_t3_05_f3_x_f4_test_methods_and_ccn_reconcile(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    for rel in (
        "rust/src/atpu/omega_atpu/hdl/host/test_atpu_send.py",
        "rust/tests/e2e_campaign/test_tier1_tier2.py",
        "rust/tests/unit/test_kernels_unit.rs",
    ):
        entry = code_inventory_index[rel]
        comp = entry["complexity"]
        test_methods = [m for m in comp["methods"] if m.get("is_test")]
        assert len(test_methods) > 0, f"{rel}: expected is_test=True methods"
        assert sum(entry["tests"].values()) > 0
        assert comp["total_ccn"] >= sum(m["ccn"] for m in comp["methods"])


@pytest.mark.tier3
def test_t3_06_f3_x_f6_governance_g4_aligns_with_inventory_or_evidence(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    rust_records_loaded: dict[str, Any],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    by_source = rust_records_loaded["by_source"]
    assert len(by_source) >= 4702
    unbacked: list[str] = []
    for src, (_, doc) in by_source.items():
        if not src.endswith((".rs", ".py")):
            continue
        inv_rel = src[len("code/") :]
        cur_entry = _current_history_entry(doc, "scoring_history", "current_scoring")
        if cur_entry is None:
            continue
        last = parse_structured_text(cur_entry.get("raw_utf8", ""), source_name=src)
        if not isinstance(last, dict):
            continue
        g4 = (last.get("gates") or {}).get("G4")
        if g4 in ("C", "B", "A", "A+"):
            inv_tests = sum(code_inventory_index.get(inv_rel, {}).get("tests", {}).values())
            ev = last.get("evidence") or []
            if inv_tests == 0 and not ev:
                unbacked.append(src)
    assert unbacked == [], f"High G4 grades lacking both tests and evidence: {unbacked[:10]}"


@pytest.mark.tier3
def test_t3_07_f4_x_f6_high_ccn_outliers_have_complete_g5_governance(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    rust_records_loaded: dict[str, Any],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    by_source = rust_records_loaded["by_source"]
    outliers = [
        f"code/{rel}"
        for rel, entry in code_inventory_index.items()
        if entry["extension"] in CODE_EXTENSIONS and entry["complexity"]["max_ccn"] > 50
    ]
    assert len(outliers) >= 1
    missing_g5: list[str] = []
    for src in outliers:
        pair = by_source.get(src)
        if pair is None:
            missing_g5.append(src)
            continue
        cur_entry = _current_history_entry(pair[1], "scoring_history", "current_scoring")
        last = parse_structured_text(cur_entry.get("raw_utf8", ""), source_name=src) if cur_entry else {}
        g5 = (last.get("gates") or {}).get("G5") if isinstance(last, dict) else None
        if g5 is None:
            missing_g5.append(src)
    assert missing_g5 == [], f"High-CCN (>50) files lacking assessed G5 gate: {missing_g5[:10]}"


@pytest.mark.tier3
def test_t3_08_f5_x_f1_dag_rust_check_paths_resolve_in_code_inventory(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    dag_master_extract_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    require_deliverable(dag_master_extract_loaded, "dag_master_extract.yaml", repo_root / "dag_master_extract.yaml")
    # Anchor check: checks_g09 files referenced by DAG must resolve inside code_inventory.yaml
    expected_checks = (
        "rust/src/checks/checks_g09/tests/test_dag_scope_counts.rs",
        "rust/src/checks/checks_g09/tests/support/lggr_custody.rs",
        "rust/src/checks/checks_g03/src/bin/validate_derivation_dag.rs",
    )
    for rel in expected_checks:
        assert rel in code_inventory_index, f"DAG-linked Rust check {rel} missing from code_inventory.yaml"


@pytest.mark.tier3
def test_t3_09_f5_x_f7_dag_lean_modules_resolve_to_lean4_and_governance(
    repo_root: Path,
    dag_master_extract_loaded: tuple[dict[str, Any] | None, str | None],
    dag_sources: dict[str, Any],
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    require_deliverable(dag_master_extract_loaded, "dag_master_extract.yaml", repo_root / "dag_master_extract.yaml")
    lean_inv = dag_sources["dag_json"].get("lean_inventory", [])
    assert len(lean_inv) == 967
    lean_set = set(lean_corpus["lean_files"])
    sibling_set = set(lean_corpus["git_lean_all"])
    by_rel = lean_records_loaded["by_rel"]

    missing_gov: list[str] = []
    missing_lean: list[str] = []
    checked = 0
    for mod in lean_inv:
        p = mod.get("source") or mod.get("path") or mod.get("file") or mod.get("rel_path")
        assert isinstance(p, str) and p, f"lean_inventory entry missing source path: {mod}"
        checked += 1
        if p not in lean_set:
            missing_lean.append(p)
            continue
        rec_rel = expected_lean_record_rel(p, sibling_set)
        if rec_rel not in by_rel:
            missing_gov.append(f"{p} -> {rec_rel}")
    assert checked == 967
    assert missing_lean == [], f"DAG lean_inventory modules missing from lean4/: {missing_lean[:10]}"
    assert missing_gov == [], f"DAG lean_inventory modules missing governance contracts: {missing_gov[:10]}"


@pytest.mark.tier3
def test_t3_10_f5_x_f8_dag_audit_preserving_protected_consumers_and_placement(
    repo_root: Path,
    dag_audit_manifest_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    require_deliverable(
        dag_audit_manifest_loaded,
        "dag_audit_manifest.yaml",
        repo_root / "dag_audit_manifest.yaml",
    )
    assert validate_dag_protected_files_intact(repo_root) == []
    non_deriv = discover_dag_non_derivations(repo_root)
    assert [p for p in non_deriv if p.endswith((".yaml", ".yml"))] == ["dag/derivations_ir.yaml"]
    for p in PROTECTED_DAG_LIVE_FILES:
        assert (repo_root / p).is_file()


@pytest.mark.tier3
def test_t3_11_f6_x_f8_rust_placement_and_569_domain_yamls_intact(
    repo_root: Path,
    rust_py_sources: dict[str, str],
    rust_records_loaded: dict[str, Any],
) -> None:
    assert find_stray_score_yamls(repo_root) == []
    dom_count, dom_errs = verify_domain_yamls_in_code(repo_root)
    assert dom_count == 569 and dom_errs == []
    missing = [src for src in rust_py_sources if src not in rust_records_loaded["by_source"]]
    assert missing == [], f"Incomplete Rust/Python coverage ({len(missing)} missing)"


@pytest.mark.tier3
def test_t3_12_f7_x_f8_lean_placement_case_parity_and_doc_yamls_accounted(
    repo_root: Path,
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    assert find_stray_score_yamls(repo_root) == []
    total_doc, matched_doc, orphan_doc = verify_lean_doc_yamls(
        lean_corpus["doc_yamls"], lean_corpus["lean_files"]
    )
    assert total_doc == 123 and len(matched_doc) == 116 and len(orphan_doc) == 7

    sibling_set = set(lean_corpus["git_lean_all"])
    by_rel = lean_records_loaded["by_rel"]
    missing = [
        src
        for src in lean_corpus["lean_files"]
        if expected_lean_record_rel(src, sibling_set) not in by_rel
    ]
    assert missing == [], f"Incomplete Lean governance coverage ({len(missing)} missing)"
