"""Verify the default immune store binds the real catalog and fails closed."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from omega_engine_prompt_civilization.use_cases import immunity

ROOT = Path(__file__).resolve().parents[3]
TRACKED = ROOT / "omega_engine_epistemic_immune_system" / "antibodies" / "pharmacy_catalog.json"


def test_default_store_reads_the_tracked_catalog() -> None:
    store = immunity.resolve_civilization_immune_store(None, ROOT, read_only=True)
    expected = set(json.loads(TRACKED.read_text(encoding="utf-8"))["antibodies"])
    assert expected
    assert store.catalog.catalog_file == TRACKED
    assert set(store.catalog.load_catalog()["antibodies"]) == expected
    assert store.residuals == ("LINEAGE_ABSENT",)


def test_read_only_missing_catalog_refuses(tmp_path: Path) -> None:
    with pytest.raises(immunity.ImmuneStoreRefusal) as error:
        immunity.resolve_civilization_immune_store(None, tmp_path, read_only=True)
    assert error.value.code == "PHARMACY_CATALOG_MISSING"
    assert str(tmp_path / "omega_engine_epistemic_immune_system" / "antibodies" / "pharmacy_catalog.json") in str(error.value)


def test_writable_store_creates_the_catalog_at_the_resolved_path(tmp_path: Path) -> None:
    store = immunity.resolve_civilization_immune_store(None, tmp_path, read_only=False)
    expected = tmp_path / "omega_engine_epistemic_immune_system" / "antibodies" / "pharmacy_catalog.json"
    assert store.catalog.catalog_file == expected
    assert expected.is_file()
    assert store.catalog.load_catalog()["antibodies"] == {}


def test_existing_lineage_does_not_report_absent(tmp_path: Path) -> None:
    store = immunity.resolve_civilization_immune_store(None, tmp_path, read_only=False)
    store.receipt_store.path.write_text("", encoding="utf-8")
    reopened = immunity.resolve_civilization_immune_store(None, tmp_path, read_only=True)
    assert reopened.receipt_store.path == store.catalog.catalog_file.parent / "lamarckian_lineage.jsonl"
    assert reopened.residuals == ()
