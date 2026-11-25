"""Tier 1 E2E tests for Feature F3: `code_inventory.yaml` 4-Tier Test Counts."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from audit_lib.inventory_validators import validate_inventory_test_counts
from tests_e2e.conftest import require_deliverable


@pytest.mark.tier1
def test_f3_all_5919_entries_valid_4tier_int_counts(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    doc = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    errs = validate_inventory_test_counts(doc)
    assert errs == [], f"Test count schema errors ({len(errs)}): {errs[:10]}"


@pytest.mark.tier1
def test_f3_omega_codex_kernels_4tier_scaffold(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    prefix = "rust/"
    expected = {
        f"{prefix}tests/unit/test_kernels_unit.rs": ("unit", 8),
        f"{prefix}tests/integration/test_wdp_po_integration.rs": ("integration", 1),
        f"{prefix}tests/e2e/test_trimodal_pipeline_e2e.rs": ("e2e", 1),
        f"{prefix}tests/mutation/test_adversarial_mutations.rs": ("mutation", 1),
    }
    for rel, (tier, min_count) in expected.items():
        assert rel in code_inventory_index, f"Missing 4-tier scaffold file {rel}"
        tests = code_inventory_index[rel].get("tests", {})
        assert tests.get(tier, 0) >= min_count, f"{rel}: expected {tier} >= {min_count}, got {tests}"


@pytest.mark.tier1
def test_f3_python_test_files_exact_counts(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    # test_atpu_send.py: 11 unittest methods; test_tier1_tier2.py: 83 test defs;
    # enforcement_generate_macros.py: 0 Python tests (string-literal #[test] only)
    atpu = code_inventory_index["rust/src/atpu/omega_atpu/hdl/host/test_atpu_send.py"]["tests"]
    assert sum(atpu.values()) == 11, f"test_atpu_send.py expected 11 total tests, got {atpu}"

    t12 = code_inventory_index["rust/tests/e2e_campaign/test_tier1_tier2.py"]["tests"]
    assert sum(t12.values()) == 83, f"test_tier1_tier2.py expected 83 total tests, got {t12}"

    macros = code_inventory_index["rust/src/core/contracts/src/enforcement_generate_macros.py"]["tests"]
    assert sum(macros.values()) == 0, f"enforcement_generate_macros.py expected 0 Python tests, got {macros}"


@pytest.mark.tier1
def test_f3_multi_cfg_test_and_cfg_not_test_files(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    for rel in (
        "rust/src/algebraic_fields/src/entropy_dichotomy.rs",
        "rust/src/algebraic_fields/src/quintic_split.rs",
        "rust/src/variety_fisher/lib.rs",
    ):
        assert rel in code_inventory_index, f"Missing {rel}"
        tests = code_inventory_index[rel]["tests"]
        assert tests["unit"] > 0, f"{rel}: expected inline unit > 0, got {tests}"


@pytest.mark.tier1
def test_f3_helper_test_modules_and_path_shims_not_inflated(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    for rel in (
        "rust/tests/cw_common/harness.rs",
        "rust/src/atpu/atpu_c5/tests/support/mod.rs",
    ):
        assert rel in code_inventory_index, f"Missing {rel}"
        tests = code_inventory_index[rel]["tests"]
        assert sum(tests.values()) == 0, f"Support/harness file {rel} should have 0 direct tests, got {tests}"
