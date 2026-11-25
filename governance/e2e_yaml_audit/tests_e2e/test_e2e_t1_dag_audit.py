"""Tier 1 E2E tests for Feature F5: Step -2 `dag/` Outside `derivations/` Audit & Extract."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from audit_lib.dag_validators import (
    PROTECTED_DAG_LIVE_FILES,
    validate_dag_audit_manifest,
    validate_dag_master_extract,
    validate_dag_protected_files_intact,
)
from tests_e2e.conftest import require_deliverable


@pytest.mark.tier1
def test_f5_protected_dag_files_intact_on_disk(repo_root: Path) -> None:
    errs = validate_dag_protected_files_intact(repo_root)
    assert errs == [], f"Protected dag/ file integrity errors: {errs}"


@pytest.mark.tier1
def test_f5_dag_audit_manifest_classifies_all_15_files(
    repo_root: Path,
    dag_audit_manifest_loaded: tuple[dict[str, Any] | None, str | None],
    dag_sources: dict[str, Any],
) -> None:
    doc = require_deliverable(
        dag_audit_manifest_loaded,
        "dag_audit_manifest.yaml",
        repo_root / "dag_audit_manifest.yaml",
    )
    errs = validate_dag_audit_manifest(doc, dag_sources["non_deriv_files"])
    assert errs == [], f"dag_audit_manifest.yaml errors: {errs}"


@pytest.mark.tier1
def test_f5_dag_audit_manifest_preserves_protected_live_inputs(
    repo_root: Path,
    dag_audit_manifest_loaded: tuple[dict[str, Any] | None, str | None],
    dag_sources: dict[str, Any],
) -> None:
    doc = require_deliverable(
        dag_audit_manifest_loaded,
        "dag_audit_manifest.yaml",
        repo_root / "dag_audit_manifest.yaml",
    )
    errs = validate_dag_audit_manifest(doc, dag_sources["non_deriv_files"])
    assert errs == []
    for rel in sorted(PROTECTED_DAG_LIVE_FILES):
        assert (repo_root / rel).is_file(), f"Protected DAG file missing on disk: {rel}"


@pytest.mark.tier1
def test_f5_dag_master_extract_matches_live_dag_totals(
    repo_root: Path,
    dag_master_extract_loaded: tuple[dict[str, Any] | None, str | None],
    dag_sources: dict[str, Any],
) -> None:
    doc = require_deliverable(
        dag_master_extract_loaded,
        "dag_master_extract.yaml",
        repo_root / "dag_master_extract.yaml",
    )
    errs = validate_dag_master_extract(
        doc,
        dag_sources["dag_json"],
        dag_sources["spine_json"],
        dag_sources["wdp_json"],
        dag_sources["layout_rows"],
    )
    assert errs == [], f"dag_master_extract.yaml errors: {errs}"


@pytest.mark.tier1
def test_f5_dag_master_extract_captures_spine_and_wdp_critiques(
    repo_root: Path,
    dag_master_extract_loaded: tuple[dict[str, Any] | None, str | None],
    dag_sources: dict[str, Any],
) -> None:
    doc = require_deliverable(
        dag_master_extract_loaded,
        "dag_master_extract.yaml",
        repo_root / "dag_master_extract.yaml",
    )
    assert len(dag_sources["spine_json"]["rungs"]) == 7
    assert len(dag_sources["spine_json"]["bands"]) == 7
    assert len(dag_sources["wdp_json"]["ADV2_WDP_NODES"]) == 517
    errs = validate_dag_master_extract(
        doc,
        dag_sources["dag_json"],
        dag_sources["spine_json"],
        dag_sources["wdp_json"],
        dag_sources["layout_rows"],
    )
    assert errs == []
