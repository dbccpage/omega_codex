"""Tier 1 E2E tests for Feature F1: `code_inventory.yaml` Enumeration & Path/Ext Completeness."""

from __future__ import annotations

from collections import Counter
from pathlib import Path
from typing import Any

import pytest

from audit_lib.inventory_validators import (
    EXPECTED_CODE_DIR_COUNT,
    EXPECTED_CODE_FILE_COUNT,
    validate_code_inventory_envelope,
    validate_inventory_enumeration,
)
from tests_e2e.conftest import require_deliverable


@pytest.mark.tier1
def test_f1_envelope_and_required_metadata(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    doc = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    errs = validate_code_inventory_envelope(doc)
    assert errs == [], f"Envelope errors: {errs}"


@pytest.mark.tier1
def test_f1_exact_5919_files_and_525_dirs(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_walk: tuple[list[str], int],
) -> None:
    doc = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    actual_files, actual_dirs = code_walk
    errs = validate_inventory_enumeration(
        doc,
        actual_files,
        actual_dirs,
        expected_file_count=EXPECTED_CODE_FILE_COUNT,
        expected_dir_count=EXPECTED_CODE_DIR_COUNT,
    )
    assert errs == [], f"Enumeration errors ({len(errs)}): {errs[:10]}"


@pytest.mark.tier1
def test_f1_34_no_ext_incl_dotfiles_and_zero_byte(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    no_ext = [rel for rel, e in code_inventory_index.items() if e.get("extension") == ""]
    assert len(no_ext) == 34, f"Expected 34 <no_ext> files, got {len(no_ext)}"
    expected_samples = (
        "rust/Makefile",
        "rust/src/.gitkeep",
        "rust/tests/.gitattributes",
        "rust/src/atpu/omega_atpu/hdl/.gitignore",
        "rust/src/atpu/atpu_c5_firmware/LICENSE-rp-rs-MIT",
    )
    for sample in expected_samples:
        assert sample in code_inventory_index, f"Missing <no_ext> sample {sample}"
        assert code_inventory_index[sample].get("extension") == ""


@pytest.mark.tier1
@pytest.mark.parametrize(
    ("rel_path", "expected_ext"),
    [
        ("rust/src/category_theory/src/mod.rs.legacy", ".legacy"),
        ("rust/src/classical_action_wave/Cargo.toml.tfqm", ".tfqm"),
        ("rust/src/runtime/runtime/src/prompt_intake_engine.rs.parked", ".parked"),
        ("rust/src/tools/lggr_forest/forest_graph_harness.rs.draft", ".draft"),
        ("rust/tests/e2e_campaign/Cargo.full_migration.toml.template", ".template"),
        ("rust/tests/e2e_campaign/tests/tier3_full_migration.rs.template", ".template"),
    ],
    ids=["legacy", "tfqm", "parked", "draft", "toml_template", "rs_template"],
)
def test_f1_double_extension_final_suffix_only(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    rel_path: str,
    expected_ext: str,
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    assert rel_path in code_inventory_index, f"Missing double-ext entry {rel_path}"
    assert code_inventory_index[rel_path].get("extension") == expected_ext


@pytest.mark.tier1
def test_f1_rare_and_binary_fixture_extensions(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    counts = Counter(e.get("extension") for e in code_inventory_index.values())
    expected_subset = {
        ".rs": 4694,
        ".yaml": 569,
        ".json": 163,
        ".toml": 107,
        ".md": 45,
        ".blob": 45,
        "": 34,
        ".lock": 21,
        ".v": 10,
        ".py": 8,
        ".txt": 7,
        ".hex": 2,
        ".autop": 2,
        ".jsonl": 2,
        ".vh": 1,
        ".pcf": 1,
        ".sh": 1,
        ".x": 1,
        ".atp": 1,
    }
    for ext, exp_count in expected_subset.items():
        assert counts[ext] == exp_count, f"Extension {ext!r} expected {exp_count}, got {counts[ext]}"


@pytest.mark.tier1
def test_f1_zero_byte_gitkeep_files_present(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    gitkeeps = (
        "rust/src/.gitkeep",
        "rust/tests/unit/.gitkeep",
        "rust/tests/integration/.gitkeep",
        "rust/tests/e2e/.gitkeep",
        "rust/tests/mutation/.gitkeep",
    )
    for gk in gitkeeps:
        assert gk in code_inventory_index, f"Missing zero-byte file {gk}"
        assert code_inventory_index[gk].get("extension") == ""
