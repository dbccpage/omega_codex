"""Tier 1 E2E tests for Feature F2: `code_inventory.yaml` Role Summaries & Claim Hygiene."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from audit_lib.claim_hygiene import find_forbidden_phrases, validate_role_summary
from audit_lib.inventory_validators import validate_inventory_summaries
from tests_e2e.conftest import require_deliverable


@pytest.mark.tier1
def test_f2_all_5919_summaries_1_to_200_chars(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    doc = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    errs = validate_inventory_summaries(doc)
    assert errs == [], f"Role summary errors ({len(errs)}): {errs[:10]}"


@pytest.mark.tier1
@pytest.mark.parametrize(
    "rel_path",
    [
        "rust/src/.gitkeep",
        "rust/tests/unit/.gitkeep",
        "rust/src/checks/checks_g03/tests/finite_chain_clock.rs",
        "rust/tests/finite_chain_clock.rs",
        "rust/src/lggr_recovery.rs",
    ],
    ids=["src_gitkeep", "unit_gitkeep", "g03_shim", "tests_shim", "facade_lib"],
)
def test_f2_zero_byte_and_shim_files_summarized(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    rel_path: str,
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    assert rel_path in code_inventory_index, f"Missing entry {rel_path}"
    summary = code_inventory_index[rel_path].get("role_summary")
    assert validate_role_summary(summary, context=rel_path) == []


@pytest.mark.tier1
def test_f2_double_ext_non_active_framing(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    targets = {
        "rust/src/runtime/runtime/src/prompt_intake_engine.rs.parked": ("parked", "inactive", "archived"),
        "rust/src/tools/lggr_forest/forest_graph_harness.rs.draft": ("draft", "harness", "inactive"),
        "rust/src/category_theory/src/mod.rs.legacy": ("legacy", "archived", "prior"),
        "rust/tests/e2e_campaign/tests/tier3_full_migration.rs.template": ("template", "scaffold"),
    }
    for rel, keywords in targets.items():
        assert rel in code_inventory_index, f"Missing {rel}"
        summary = str(code_inventory_index[rel].get("role_summary", "")).lower()
        assert any(kw in summary for kw in keywords), (
            f"{rel}: summary {summary!r} should identify non-active status ({keywords})"
        )


@pytest.mark.tier1
def test_f2_poison_yaml_fixtures_accurately_framed(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    poison_entries = [
        (rel, entry)
        for rel, entry in code_inventory_index.items()
        if rel.startswith("rust/src/core/contracts/fixtures/v1/poison/")
    ]
    assert len(poison_entries) == 9, f"Expected 9 poison fixture YAMLs, got {len(poison_entries)}"
    for rel, entry in poison_entries:
        summary = str(entry.get("role_summary", "")).lower()
        assert any(w in summary for w in ("poison", "negative", "invalid", "fixture", "rejection")), (
            f"{rel}: summary {summary!r} must frame fixture as negative/poison test input"
        )


@pytest.mark.tier1
def test_f2_claim_hygiene_zero_forbidden_phrases(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    violations: list[str] = []
    for rel, entry in code_inventory_index.items():
        summary = entry.get("role_summary")
        if not isinstance(summary, str):
            violations.append(f"{rel}: non-string summary")
            continue
        hits = find_forbidden_phrases(summary)
        if hits:
            violations.append(f"{rel}: {hits} in {summary!r}")
    assert violations == [], f"Claim hygiene violations ({len(violations)}): {violations[:10]}"
