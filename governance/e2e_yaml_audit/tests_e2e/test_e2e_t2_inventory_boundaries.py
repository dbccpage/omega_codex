"""Tier 2 E2E boundary, corner, and adversarial tests for Features F1-F4 (`code_inventory.yaml`)."""

from __future__ import annotations

import ast
from pathlib import Path
from typing import Any
import unicodedata

import lizard
import mccabe
import pytest

from audit_lib.inventory_validators import CODE_EXTENSIONS
from audit_lib.repo_discovery import (
    BUILD_SKIP_DIRS,
    count_python_test_defs,
    count_rust_test_attrs,
)
from tests_e2e.conftest import require_deliverable


# --- F1 Boundaries (5 tests) ---


@pytest.mark.tier2
def test_t2_f1_zero_build_cache_paths_leaked(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    leaked = [
        rel
        for rel in code_inventory_index
        if any(seg in BUILD_SKIP_DIRS for seg in rel.split("/")[:-1])
        or rel.endswith(".pyc")
        or "oversize-1795270464370255600.atp" in rel
    ]
    assert leaked == [], f"Build/cache paths leaked into code_inventory.yaml: {leaked[:10]}"


@pytest.mark.tier2
def test_t2_f1_posix_slashes_and_no_drive_letters(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    bad = [
        rel
        for rel in code_inventory_index
        if "\\" in rel or rel.startswith("/") or (len(rel) >= 2 and rel[1] == ":")
    ]
    assert bad == [], f"Non-POSIX or absolute paths in code_inventory.yaml: {bad[:10]}"


@pytest.mark.tier2
def test_t2_f1_single_file_orphan_dir_lggr_forest_present(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    target = "rust/src/tools/lggr_forest/forest_graph_harness.rs.draft"
    assert target in code_inventory_index, f"Missing single-file dir entry {target}"
    assert code_inventory_index[target]["extension"] == ".draft"


@pytest.mark.tier2
def test_t2_f1_exact_5_gitkeep_and_22_license_files(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    gitkeeps = [e for e in code_inventory_index.values() if e["filename"] == ".gitkeep"]
    licenses = [e for e in code_inventory_index.values() if e["filename"].startswith("LICENSE")]
    assert len(gitkeeps) == 5, f"Expected 5 .gitkeep files, got {len(gitkeeps)}"
    assert len(licenses) == 22, f"Expected 22 LICENSE* files, got {len(licenses)}"
    assert all(e["extension"] == "" for e in gitkeeps + licenses)


@pytest.mark.tier2
def test_t2_f1_live_code_walk_excludes_pycache_matches_git_5919(
    code_walk: tuple[list[str], int],
    code_git_files: list[str],
) -> None:
    rel_files, dir_count = code_walk
    assert len(rel_files) == 5720
    assert dir_count == 517
    git_stripped = sorted(p[len("code/") :] for p in code_git_files)
    assert rel_files == git_stripped, "Non-build os.walk(code/) diverged from git ls-files -- code/"


# --- F2 Boundaries (5 tests) ---


@pytest.mark.tier2
def test_t2_f2_no_boilerplate_identical_summaries_across_files(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    by_summary: dict[str, list[str]] = {}
    for rel, entry in code_inventory_index.items():
        s = str(entry.get("role_summary", "")).strip()
        by_summary.setdefault(s, []).append(rel)
    worst_text, worst_paths = max(by_summary.items(), key=lambda kv: len(kv[1]))
    assert len(worst_paths) <= 50, (
        f"Excessive identical boilerplate summary ({len(worst_paths)} files): {worst_text!r}"
    )


@pytest.mark.tier2
def test_t2_f2_tiny_files_5_lines_or_less_have_valid_summaries(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    tiny_samples = (
        "rust/src/lggr_recovery.rs",
        "rust/src/algebraic_fields/src/lib.rs",
        "rust/src/checks/checks_g07/src/bin/check_fixed_basis_fit.rs",
    )
    for rel in tiny_samples:
        s = code_inventory_index[rel]["role_summary"]
        assert isinstance(s, str) and 10 <= len(s.strip()) <= 200, f"{rel}: weak summary {s!r}"


@pytest.mark.tier2
def test_t2_f2_no_control_chars_or_newlines_in_role_summaries(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    bad = [
        rel
        for rel, entry in code_inventory_index.items()
        if any(
            unicodedata.category(ch) in ("Cc", "Cf") or ch in ("\u2028", "\u2029")
            for ch in str(entry.get("role_summary", ""))
        )
    ]
    assert bad == [], f"Control characters/newlines found in summaries: {bad[:10]}"


@pytest.mark.tier2
def test_t2_f2_summary_does_not_repeat_raw_filename_only(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    trivial = [
        rel
        for rel, entry in code_inventory_index.items()
        if str(entry.get("role_summary", "")).strip() in (entry["filename"], rel)
    ]
    assert trivial == [], f"Trivial filename-only summaries found: {trivial[:10]}"


@pytest.mark.tier2
def test_t2_f2_boundary_length_distribution_all_between_1_and_200(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    lengths = [len(str(e.get("role_summary", ""))) for e in code_inventory_index.values()]
    assert min(lengths) >= 1 and max(lengths) <= 200


# --- F3 Boundaries (5 tests) ---


@pytest.mark.tier2
def test_t2_f3_enforcement_generate_macros_zero_python_tests(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    rel = "rust/src/core/contracts/src/enforcement_generate_macros.py"
    tests = code_inventory_index[rel]["tests"]
    assert sum(tests.values()) == 0, f"{rel}: string-literal #[test] falsely counted as Python tests: {tests}"


@pytest.mark.tier2
def test_t2_f3_live_ast_python_test_counts_exact_8_files(repo_root: Path) -> None:
    py_paths = sorted((repo_root / "code/rust").rglob("*.py"))
    assert len(py_paths) == 8
    counts = {
        p.relative_to(repo_root / "code").as_posix(): count_python_test_defs(p.read_text(encoding="utf-8"))
        for p in py_paths
    }
    assert counts["rust/src/atpu/omega_atpu/hdl/host/test_atpu_send.py"] == 11
    assert counts["rust/tests/e2e_campaign/test_tier1_tier2.py"] == 83
    assert counts["rust/src/core/contracts/src/enforcement_generate_macros.py"] == 0


@pytest.mark.tier2
def test_t2_f3_live_rust_inline_attr_scan_finds_multi_cfg_and_cfg_not_test(repo_root: Path) -> None:
    ent = count_rust_test_attrs(
        (repo_root / "code/rust/src/algebraic_fields/src/entropy_dichotomy.rs").read_text(encoding="utf-8")
    )
    vf = count_rust_test_attrs(
        (repo_root / "code/rust/src/variety_fisher/lib.rs").read_text(encoding="utf-8")
    )
    assert ent["cfg_test"] >= 6 and ent["test_attrs"] > 0
    assert vf["cfg_not_test"] >= 1 and vf["cfg_test"] >= 1 and vf["test_attrs"] > 0


@pytest.mark.tier2
def test_t2_f3_multi_cfg_test_files_summed_without_truncation(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    rel = "rust/src/algebraic_fields/src/entropy_dichotomy.rs"
    expected_attrs = count_rust_test_attrs((repo_root / "code" / rel).read_text(encoding="utf-8"))["test_attrs"]
    actual_unit = code_inventory_index[rel]["tests"]["unit"]
    assert actual_unit >= expected_attrs, (
        f"{rel}: unit={actual_unit} truncated below live #[test] count={expected_attrs}"
    )


@pytest.mark.tier2
def test_t2_f3_4_tier_counts_strict_non_bool_ints_and_no_negative(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    for rel, entry in code_inventory_index.items():
        t = entry["tests"]
        for tier in ("unit", "integration", "e2e", "mutation"):
            val = t[tier]
            assert type(val) is int and val >= 0, f"{rel}: tests.{tier}={val!r} invalid"


# --- F4 Boundaries (5 tests) ---


@pytest.mark.tier2
def test_t2_f4_all_8_python_files_scored_with_mccabe_or_lizard(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    py_entries = [e for e in code_inventory_index.values() if e["extension"] == ".py"]
    assert len(py_entries) == 8
    for entry in py_entries:
        comp = entry["complexity"]
        assert comp["file_nloc"] > 0, f"{entry['rel_path']}: expected file_nloc > 0"
        assert comp["total_ccn"] > 0, f"{entry['rel_path']}: expected total_ccn > 0"


@pytest.mark.tier2
def test_t2_f4_live_lizard_and_mccabe_run_on_edge_py_files(repo_root: Path) -> None:
    macros_path = repo_root / "code/rust/src/core/contracts/src/enforcement_generate_macros.py"
    src = macros_path.read_text(encoding="utf-8")
    liz = lizard.analyze_file.analyze_source_code(str(macros_path), src)
    assert len(liz.function_list) == 0
    visitor = mccabe.PathGraphingAstVisitor()
    visitor.preorder(ast.parse(src), visitor)
    assert max(g.complexity() for g in visitor.graphs.values()) >= 8


@pytest.mark.tier2
def test_t2_f4_double_ext_parked_draft_legacy_template_not_scored_as_rust(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    for rel in (
        "rust/src/category_theory/src/mod.rs.legacy",
        "rust/src/runtime/runtime/src/prompt_intake_engine.rs.parked",
        "rust/src/tools/lggr_forest/forest_graph_harness.rs.draft",
        "rust/tests/e2e_campaign/tests/tier3_full_migration.rs.template",
    ):
        comp = code_inventory_index[rel].get("complexity")
        assert comp is None, f"{rel}: non-code file must have complexity=None, got {comp}"


@pytest.mark.tier2
def test_t2_f4_binary_blob_hex_lock_files_not_scored_as_code(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    non_code = [
        entry
        for entry in code_inventory_index.values()
        if entry["extension"] in (".blob", ".hex", ".lock", ".pcf")
    ]
    assert len(non_code) == 45 + 2 + 21 + 1
    for entry in non_code:
        comp = entry.get("complexity")
        assert comp is None, f"{entry['rel_path']}: non-code file must have complexity=None, got {comp}"


@pytest.mark.tier2
def test_t2_f4_no_method_has_zero_ccn_or_inverted_lines(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    for rel, entry in code_inventory_index.items():
        if entry["extension"] not in CODE_EXTENSIONS:
            continue
        for m in entry["complexity"]["methods"]:
            assert 1 <= m["start_line"] <= m["end_line"], f"{rel}: bad line range in {m}"
            assert m["ccn"] >= 1, f"{rel}: zero/negative CCN in {m}"
