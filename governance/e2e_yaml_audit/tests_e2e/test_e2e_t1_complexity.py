"""Tier 1 E2E tests for Feature F4: `code_inventory.yaml` Python-Tool Complexity Scoring."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
from audit_lib.inventory_validators import (
    CODE_EXTENSIONS,
    validate_inventory_complexity,
)
from tests_e2e.conftest import require_deliverable


@pytest.mark.tier1
def test_f4_all_4756_rs_and_8_py_have_complexity(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    doc = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    errs = validate_inventory_complexity(doc)
    assert errs == [], f"Complexity validation errors ({len(errs)}): {errs[:10]}"
    scored = [rel for rel, e in code_inventory_index.items() if e.get("extension") in CODE_EXTENSIONS]
    assert len(scored) == 4702, f"Expected 4702 (.rs + .py) scored files, got {len(scored)}"


@pytest.mark.tier1
def test_f4_zero_func_rs_and_py_script_boundary(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    for rel in (
        "rust/src/lggr_recovery.rs",
        "rust/src/algebraic_fields/src/lib.rs",
        "rust/src/checks/checks_g03/tests/finite_chain_clock.rs",
    ):
        comp = code_inventory_index[rel]["complexity"]
        assert comp["methods"] == [], f"{rel}: 0-func Rust file expected methods==[], got {comp['methods']}"
        assert comp["total_ccn"] == 0 and comp["max_ccn"] == 0 and float(comp["avg_ccn"]) == 0.0

    macros_comp = code_inventory_index["rust/src/core/contracts/src/enforcement_generate_macros.py"]["complexity"]
    assert macros_comp["file_nloc"] > 0
    assert macros_comp["max_ccn"] >= 8 or macros_comp["total_ccn"] >= 8, (
        f"enforcement_generate_macros.py must reflect mccabe top-level complexity (>=8), got {macros_comp}"
    )


@pytest.mark.tier1
def test_f4_high_ccn_outlier_strong_coupling_area_law(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    rel = "rust/src/qed/src/fqcd/strong_coupling_area_law.rs"
    comp = code_inventory_index[rel]["complexity"]
    assert comp["max_ccn"] >= 200, f"{rel}: expected high CCN outlier (>=200), got {comp['max_ccn']}"
    witness_fn = [
        m for m in comp["methods"] if m.get("name") == "verify_fqcd_strong_coupling_area_law_witness"
    ]
    assert witness_fn and witness_fn[0]["ccn"] >= 200, (
        f"{rel}: expected verify_fqcd_strong_coupling_area_law_witness CCN >= 200, got {witness_fn}"
    )


@pytest.mark.tier1
def test_f4_non_code_extensions_no_fake_methods(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    non_code = [e for e in code_inventory_index.values() if e.get("extension") not in CODE_EXTENSIONS]
    assert len(non_code) == 5720 - 4702
    for entry in non_code:
        comp = entry.get("complexity")
        assert comp is None, (
            f"{entry['rel_path']}: non-code file must have complexity=None, got {comp}"
        )


@pytest.mark.tier1
def test_f4_method_line_ranges_and_ccn_consistency(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    checked = 0
    for rel, entry in code_inventory_index.items():
        if entry.get("extension") not in CODE_EXTENSIONS:
            continue
        comp = entry["complexity"]
        methods = comp["methods"]
        if not methods:
            continue
        checked += 1
        assert comp["max_ccn"] >= max(m["ccn"] for m in methods), f"{rel}: max_ccn < max method ccn"
        assert comp["total_ccn"] >= sum(m["ccn"] for m in methods), f"{rel}: total_ccn < sum method ccn"
        assert comp["max_ccn"] <= comp["total_ccn"], f"{rel}: max_ccn > total_ccn"
        assert float(comp["avg_ccn"]) <= float(comp["max_ccn"]) + 1e-6, f"{rel}: avg_ccn > max_ccn"
    assert checked > 4000, f"Expected >4000 files with methods, got {checked}"
