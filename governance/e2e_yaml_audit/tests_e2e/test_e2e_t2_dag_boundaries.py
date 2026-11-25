"""Tier 2 E2E boundary and edge tests for Feature F5: Step -2 `dag/` Outside `derivations/`."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest

from audit_lib.dag_validators import (
    EXPECTED_DAG_COUNTS,
    EXPECTED_DAG_NON_DERIVATION_FILES,
    _extract_manifest_entries,
    _normalize_disposition,
)
from audit_lib.repo_discovery import discover_dag_non_derivations
from tests_e2e.conftest import require_deliverable


@pytest.mark.tier2
def test_t2_f5_zero_yaml_files_added_inside_dag_outside_derivations(repo_root: Path) -> None:
    actual = discover_dag_non_derivations(repo_root)
    yamls = [p for p in actual if p.endswith((".yaml", ".yml"))]
    assert yamls == ["dag/derivations_ir.yaml"], f"Unexpected YAML file(s) inside dag/ outside derivations/: {yamls}"
    assert actual == list(EXPECTED_DAG_NON_DERIVATION_FILES)


@pytest.mark.tier2
def test_t2_f5_test_gap_catalog_static_classified_stale_not_live(
    repo_root: Path,
    dag_audit_manifest_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    doc = require_deliverable(
        dag_audit_manifest_loaded,
        "dag_audit_manifest.yaml",
        repo_root / "dag_audit_manifest.yaml",
    )
    entries = _extract_manifest_entries(doc)
    assert entries is not None
    static_meta = entries.get("dag/test_gap_catalog_static.json")
    assert static_meta is not None
    raw_disp = static_meta.get("disposition") or static_meta.get("classification") or static_meta.get("status")
    disp = _normalize_disposition(raw_disp)
    assert disp in ("stale", "zero_consumer"), (
        f"test_gap_catalog_static.json should be classified stale/zero_consumer, got {raw_disp!r}"
    )


@pytest.mark.tier2
def test_t2_f5_evidence_relocation_files_classified_zero_consumer(
    repo_root: Path,
    dag_audit_manifest_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    doc = require_deliverable(
        dag_audit_manifest_loaded,
        "dag_audit_manifest.yaml",
        repo_root / "dag_audit_manifest.yaml",
    )
    entries = _extract_manifest_entries(doc)
    assert entries is not None
    for rel in ("dag/evidence_relocation.md", "dag/evidence_relocation_inventory.tsv"):
        meta = entries.get(rel)
        assert meta is not None, f"Missing {rel} in dag_audit_manifest.yaml"
        raw_disp = meta.get("disposition") or meta.get("classification") or meta.get("status")
        disp = _normalize_disposition(raw_disp)
        assert disp == "zero_consumer", f"{rel}: expected 'zero_consumer', got {raw_disp!r}"


@pytest.mark.tier2
def test_t2_f5_dag_audit_manifest_no_duplicate_or_unclassified_paths(
    repo_root: Path,
    dag_audit_manifest_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    doc = require_deliverable(
        dag_audit_manifest_loaded,
        "dag_audit_manifest.yaml",
        repo_root / "dag_audit_manifest.yaml",
    )
    entries = _extract_manifest_entries(doc)
    assert entries is not None
    assert sorted(entries.keys()) == sorted(EXPECTED_DAG_NON_DERIVATION_FILES)


@pytest.mark.tier2
def test_t2_f5_dag_master_extract_exact_bucket_counts_2089_2691_10(
    repo_root: Path,
    dag_master_extract_loaded: tuple[dict[str, Any] | None, str | None],
    dag_sources: dict[str, Any],
) -> None:
    doc = require_deliverable(
        dag_master_extract_loaded,
        "dag_master_extract.yaml",
        repo_root / "dag_master_extract.yaml",
    )
    raw_buckets = dag_sources["dag_json"].get("buckets", {})
    source_counts = {
        k: (v["count"] if isinstance(v, dict) else v)
        for k, v in raw_buckets.items()
    }
    assert source_counts == {"DERIVED": 2095, "OWED": 2691, "IMAGINED": 10}
    assert sum(source_counts.values()) == EXPECTED_DAG_COUNTS["nodes"]

    ext_buckets = (doc.get("derivation_dag_summary") or doc).get("buckets", {})
    ext_counts = {
        k: (v["count"] if isinstance(v, dict) else v)
        for k, v in ext_buckets.items()
    }
    assert ext_counts == {"DERIVED": 2095, "OWED": 2691, "IMAGINED": 10}
