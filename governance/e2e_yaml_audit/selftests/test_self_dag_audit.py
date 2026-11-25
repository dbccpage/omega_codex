"""Hermetic positive and poisoned negative-control self-tests for F5 DAG validators."""

from __future__ import annotations

import copy
import csv
import json
from pathlib import Path
from typing import Any

import pytest

from audit_lib.dag_validators import (
    EXPECTED_DAG_COUNTS,
    EXPECTED_DAG_NON_DERIVATION_FILES,
    validate_dag_audit_manifest,
    validate_dag_master_extract,
    validate_dag_protected_files_intact,
)
from audit_lib.fixtures_factory import build_valid_dag_extract, build_valid_dag_manifest


@pytest.mark.selftest
def test_self_dag_manifest_and_extract_valid_pass() -> None:
    manifest = build_valid_dag_manifest()
    extract = build_valid_dag_extract()
    dag_json = {
        "nodes": [{}] * EXPECTED_DAG_COUNTS["nodes"],
        "edges": [{}] * EXPECTED_DAG_COUNTS["edges"],
        "lean_inventory": [{"theorem_count": EXPECTED_DAG_COUNTS["lean_theorems"]}]
        + [{"theorem_count": 0}] * (EXPECTED_DAG_COUNTS["lean_modules"] - 1),
        "terms_catalog": [{}] * EXPECTED_DAG_COUNTS["terms_catalog"],
    }
    spine_json = {
        "rungs": [{}] * EXPECTED_DAG_COUNTS["codex_spine_rungs"],
        "bands": [{}] * EXPECTED_DAG_COUNTS["codex_spine_bands"],
    }
    wdp_json = {
        "ADV2_WDP_NODES": [{}] * EXPECTED_DAG_COUNTS["wdp_critiques_nodes"],
    }

    assert validate_dag_audit_manifest(manifest, EXPECTED_DAG_NON_DERIVATION_FILES) == []
    assert (
        validate_dag_master_extract(
            extract,
            dag_json,
            spine_json,
            wdp_json,
            EXPECTED_DAG_COUNTS["derivation_layout_rows"],
        )
        == []
    )


@pytest.mark.selftest
def test_self_dag_manifest_rejects_missing_file_and_protected_delete() -> None:
    manifest = build_valid_dag_manifest()
    poison = copy.deepcopy(manifest)
    poison["files"] = poison["files"][:-1]
    errs = validate_dag_audit_manifest(poison, EXPECTED_DAG_NON_DERIVATION_FILES)
    assert any("expected 40" in e for e in errs)

    poison_del = copy.deepcopy(manifest)
    for item in poison_del["files"]:
        if item["rel_path"] == "dag/derivation_layout.tsv":
            item["disposition"] = "stale"
            item["delete"] = True
    errs_del = validate_dag_audit_manifest(poison_del, EXPECTED_DAG_NON_DERIVATION_FILES)
    assert any("protected DAG input must have disposition 'live'" in e for e in errs_del)
    assert any("must never be marked for deletion" in e for e in errs_del)


@pytest.mark.selftest
def test_self_dag_extract_rejects_metric_drift() -> None:
    extract = build_valid_dag_extract()
    poison = copy.deepcopy(extract)
    poison["derivation_dag"]["nodes"] = 4789
    poison["wdp_adversarial_critiques"]["wdp_nodes"] = 500
    dag_json = {
        "nodes": [{}] * EXPECTED_DAG_COUNTS["nodes"],
        "edges": [{}] * EXPECTED_DAG_COUNTS["edges"],
        "lean_inventory": [{"theorem_count": EXPECTED_DAG_COUNTS["lean_theorems"]}]
        + [{"theorem_count": 0}] * (EXPECTED_DAG_COUNTS["lean_modules"] - 1),
        "terms_catalog": [{}] * EXPECTED_DAG_COUNTS["terms_catalog"],
    }
    spine_json = {"rungs": [{}] * 7, "bands": [{}] * 7}
    wdp_json = {"ADV2_WDP_NODES": [{}] * 517}

    errs = validate_dag_master_extract(poison, dag_json, spine_json, wdp_json, 2045)
    assert any(f"'nodes' expected {EXPECTED_DAG_COUNTS['nodes']}" in e for e in errs)
    assert any("'wdp_critiques_nodes' expected 517" in e for e in errs)


@pytest.mark.selftest
def test_self_dag_protected_files_intact_detects_missing_layout(tmp_path: Path) -> None:
    dag_dir = tmp_path / "dag"
    dag_dir.mkdir(parents=True)
    for rel in EXPECTED_DAG_NON_DERIVATION_FILES:
        if rel == "dag/derivation_layout.tsv":
            continue
        p = tmp_path / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text("{}", encoding="utf-8")
    errs = validate_dag_protected_files_intact(tmp_path)
    assert any("missing protected dag/derivation_layout.tsv" in e for e in errs)


def _write_valid_protected_dag_tree(root: Path) -> None:
    dag_dir = root / "dag"
    dag_dir.mkdir(parents=True, exist_ok=True)
    for rel in EXPECTED_DAG_NON_DERIVATION_FILES:
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text("{}", encoding="utf-8")

    (root / "dag/README.md").write_text(
        f"# Omega Codex DAG\nContains {EXPECTED_DAG_COUNTS['nodes']:,} nodes.\n", encoding="utf-8"
    )
    (root / "dag/codex_spine.json").write_text(
        json.dumps({"rungs": [{}] * 7, "bands": [{}] * 7}), encoding="utf-8"
    )
    (root / "dag/wdp_adversarial_critiques.json").write_text(
        json.dumps({"ADV2_WDP_NODES": [{}] * 517}), encoding="utf-8"
    )
    (root / "dag/derivation_dag.json").write_text(
        json.dumps(
            {
                "nodes": [{}] * EXPECTED_DAG_COUNTS["nodes"],
                "edges": [{}] * EXPECTED_DAG_COUNTS["edges"],
                "lean_inventory": [{}] * EXPECTED_DAG_COUNTS["lean_modules"],
                "claim_hygiene_scope": {"supports": "bounded"},
            }
        ),
        encoding="utf-8",
    )
    with (root / "dag/derivation_layout.tsv").open("w", encoding="utf-8", newline="") as fh:
        w = csv.writer(fh, delimiter="\t")
        w.writerow(["previous_path", "current_path", "previous_git_blob", "kind"])
        for i in range(2045):
            w.writerow([f"a/{i}", f"b/{i}", "0" * 40, "relocated"])


@pytest.mark.selftest
def test_self_dag_protected_files_intact_valid_and_corrupted_controls(tmp_path: Path) -> None:
    _write_valid_protected_dag_tree(tmp_path)
    assert validate_dag_protected_files_intact(tmp_path) == []

    # Corrupt codex_spine.json
    (tmp_path / "dag/codex_spine.json").write_text("{CORRUPT", encoding="utf-8")
    errs_spine = validate_dag_protected_files_intact(tmp_path)
    assert any("codex_spine.json invalid JSON" in e for e in errs_spine)

    # Restore codex_spine, truncate README.md
    _write_valid_protected_dag_tree(tmp_path)
    (tmp_path / "dag/README.md").write_text("", encoding="utf-8")
    errs_readme = validate_dag_protected_files_intact(tmp_path)
    assert any("README.md is empty" in e for e in errs_readme)

    # Restore README, corrupt derivation_layout.tsv to 1-column garbage
    _write_valid_protected_dag_tree(tmp_path)
    (tmp_path / "dag/derivation_layout.tsv").write_text("garbage\n" * 2046, encoding="utf-8")
    errs_tsv = validate_dag_protected_files_intact(tmp_path)
    assert any("derivation_layout.tsv header expected" in e for e in errs_tsv)

    # Restore TSV, corrupt wdp_adversarial_critiques.json node count
    _write_valid_protected_dag_tree(tmp_path)
    (tmp_path / "dag/wdp_adversarial_critiques.json").write_text(
        json.dumps({"ADV2_WDP_NODES": [{}] * 10}), encoding="utf-8"
    )
    errs_wdp = validate_dag_protected_files_intact(tmp_path)
    assert any("ADV2_WDP_NODES expected 517" in e for e in errs_wdp)


@pytest.mark.selftest
def test_self_dag_extract_rejects_decoy_shadowing_and_section_conflict() -> None:
    dag_json = {
        "nodes": [{}] * EXPECTED_DAG_COUNTS["nodes"],
        "edges": [{}] * EXPECTED_DAG_COUNTS["edges"],
        "lean_inventory": [{"theorem_count": EXPECTED_DAG_COUNTS["lean_theorems"]}]
        + [{"theorem_count": 0}] * (EXPECTED_DAG_COUNTS["lean_modules"] - 1),
        "terms_catalog": [{}] * EXPECTED_DAG_COUNTS["terms_catalog"],
    }
    spine_json = {"rungs": [{}] * 7, "bands": [{}] * 7}
    wdp_json = {"ADV2_WDP_NODES": [{}] * 517}

    extract = build_valid_dag_extract()
    shadowed = {"decoy_first": {"total_nodes": EXPECTED_DAG_COUNTS["nodes"]}, **copy.deepcopy(extract)}
    shadowed["derivation_dag"]["nodes"] = EXPECTED_DAG_COUNTS["nodes"] - 1
    errs_shadow = validate_dag_master_extract(shadowed, dag_json, spine_json, wdp_json, 2045)
    assert any(
        f"'nodes' expected {EXPECTED_DAG_COUNTS['nodes']}, got {EXPECTED_DAG_COUNTS['nodes'] - 1}" in e
        for e in errs_shadow
    )

    conflicting = copy.deepcopy(extract)
    conflicting["derivation_dag_summary"] = {"total_nodes": EXPECTED_DAG_COUNTS["nodes"]}
    conflicting["derivation_dag"]["nodes"] = EXPECTED_DAG_COUNTS["nodes"] - 1
    errs_conflict = validate_dag_master_extract(conflicting, dag_json, spine_json, wdp_json, 2045)
    assert any("conflicting canonical values for 'nodes'" in e for e in errs_conflict)


@pytest.mark.selftest
def test_self_dag_manifest_rejects_empty_files_fallthrough_and_string_delete() -> None:
    valid_list = build_valid_dag_manifest()["files"]
    errs_empty = validate_dag_audit_manifest(
        {"schema_version": "omega.dag_audit_manifest.v1", "files": {}},
        EXPECTED_DAG_NON_DERIVATION_FILES,
    )
    assert any("expected 40 classified files, got 0" in e for e in errs_empty)

    poison_or = {"schema_version": "omega.dag_audit_manifest.v1", "files": {}, "dag_files": valid_list}
    errs_or = validate_dag_audit_manifest(poison_or, EXPECTED_DAG_NON_DERIVATION_FILES)
    assert any("missing/invalid 'files'" in e for e in errs_or)

    poison_dual = copy.deepcopy(build_valid_dag_manifest())
    poisoned_dag_files = copy.deepcopy(valid_list)
    for item in poisoned_dag_files:
        if item["rel_path"] == "dag/README.md":
            item["delete"] = True
    poison_dual["dag_files"] = poisoned_dag_files
    errs_dual = validate_dag_audit_manifest(poison_dual, EXPECTED_DAG_NON_DERIVATION_FILES)
    assert any("missing/invalid 'files'" in e for e in errs_dual)

    poison_str_del = copy.deepcopy(build_valid_dag_manifest())
    for item in poison_str_del["files"]:
        if item["rel_path"] == "dag/derivation_layout.tsv":
            item["delete"] = "true"
    errs_del = validate_dag_audit_manifest(poison_str_del, EXPECTED_DAG_NON_DERIVATION_FILES)
    assert any("'delete' must be bool" in e for e in errs_del)
    assert any("must never be marked for deletion" in e for e in errs_del)

    # Dynamic count matches len(actual_dag_files) when subset of 14 files is supplied
    subset_14 = EXPECTED_DAG_NON_DERIVATION_FILES[:-1]
    manifest_14 = {"schema_version": "omega.dag_audit_manifest.v1", "files": valid_list[:-1]}
    assert validate_dag_audit_manifest(manifest_14, subset_14) == []


@pytest.mark.selftest
def test_self_dag_closes_c6_c7_c8_bypasses(tmp_path: Path) -> None:
    dag_json = {
        "nodes": [{}] * EXPECTED_DAG_COUNTS["nodes"],
        "edges": [{}] * EXPECTED_DAG_COUNTS["edges"],
        "lean_inventory": [{"theorem_count": EXPECTED_DAG_COUNTS["lean_theorems"]}]
        + [{"theorem_count": 0}] * (EXPECTED_DAG_COUNTS["lean_modules"] - 1),
        "terms_catalog": [{}] * EXPECTED_DAG_COUNTS["terms_catalog"],
    }
    spine_json = {"rungs": [{}] * 7, "bands": [{}] * 7}
    wdp_json = {"ADV2_WDP_NODES": [{}] * 517}

    # C6: omitting canonical sections must NOT fall back to nested decoy keys
    c6_extract = {
        "decoy_first": {
            "nodes": EXPECTED_DAG_COUNTS["nodes"],
            "edges": EXPECTED_DAG_COUNTS["edges"],
            "lean_modules": EXPECTED_DAG_COUNTS["lean_modules"],
            "lean_theorems": EXPECTED_DAG_COUNTS["lean_theorems"],
            "terms_catalog": EXPECTED_DAG_COUNTS["terms_catalog"],
            "rungs": 7,
            "bands": 7,
            "layout_rows": 2045,
            "wdp_nodes": 517,
        },
        "custom_dag_summary": {"nodes": 0, "edges": 0},
    }
    errs_c6 = validate_dag_master_extract(c6_extract, dag_json, spine_json, wdp_json, 2045)
    assert any("missing metric for 'nodes'" in e for e in errs_c6)

    # C7: unanchored substring wrapping node count in dag/README.md must fail reference check
    _write_valid_protected_dag_tree(tmp_path)
    (tmp_path / "dag/README.md").write_text(
        f"# Fake README referencing bug 1{EXPECTED_DAG_COUNTS['nodes']}0.\n", encoding="utf-8"
    )
    errs_c7 = validate_dag_protected_files_intact(tmp_path)
    assert any(f"README.md missing {EXPECTED_DAG_COUNTS['nodes']:,} node reference" in e for e in errs_c7)

    # C8: empty consumers list or empty dict consumers on PROTECTED_DAG_LIVE_FILES must fail
    c8_list = copy.deepcopy(build_valid_dag_manifest())
    for item in c8_list["files"]:
        if item["rel_path"] == "dag/README.md":
            item["consumers"] = []
    errs_c8_list = validate_dag_audit_manifest(c8_list, EXPECTED_DAG_NON_DERIVATION_FILES)
    assert any("dag/README.md: protected DAG input must have non-empty consumers" in e for e in errs_c8_list)

    c8_dict_empty = copy.deepcopy(build_valid_dag_manifest())
    for item in c8_dict_empty["files"]:
        if item["rel_path"] == "dag/README.md":
            item["consumers"] = {"compile_time": [], "rust_crates_and_tests_count": 0}
    errs_c8_dict = validate_dag_audit_manifest(c8_dict_empty, EXPECTED_DAG_NON_DERIVATION_FILES)
    assert any("dag/README.md: protected DAG input must have non-empty consumers" in e for e in errs_c8_dict)

    c8_dict_valid = copy.deepcopy(build_valid_dag_manifest())
    for item in c8_dict_valid["files"]:
        if item["rel_path"] == "dag/README.md":
            item["consumers"] = {"compile_time": [], "rust_crates_and_tests_count": 67}
    assert validate_dag_audit_manifest(c8_dict_valid, EXPECTED_DAG_NON_DERIVATION_FILES) == []


@pytest.mark.selftest
def test_self_dag_manifest_closes_new6_new7_new8_bypasses() -> None:
    # NEW-6: dict consumers with only blank strings inside nested lists must fail
    new6 = copy.deepcopy(build_valid_dag_manifest())
    for item in new6["files"]:
        if item["rel_path"] == "dag/README.md":
            item["consumers"] = {"compile_time": [""], "python_apps_and_ci": ["   "]}
    errs_new6 = validate_dag_audit_manifest(new6, EXPECTED_DAG_NON_DERIVATION_FILES)
    assert any("dag/README.md: protected DAG input must have non-empty consumers" in e for e in errs_new6)

    # NEW-7: dict-shaped manifest with duplicate normalized keys ('README.md' + 'dag/README.md') must fail
    valid_items = copy.deepcopy(build_valid_dag_manifest())["files"]
    dict_entries: dict[str, Any] = {item["rel_path"]: item for item in valid_items}
    dup_dict = {
        "README.md": {"disposition": "stale", "delete": True, "consumers": [], "rationale": "bad"},
        **dict_entries,
    }
    errs_new7 = validate_dag_audit_manifest(
        {"schema_version": "omega.dag_audit_manifest.v1", "files": dup_dict},
        EXPECTED_DAG_NON_DERIVATION_FILES,
    )
    assert any("missing/invalid 'files'" in e for e in errs_new7)

    # NEW-8: dict-shaped manifest with non-dict entry value must fail
    bad_val_dict = {**dict_entries, "dag/evil.txt": "not_a_dict"}
    errs_new8 = validate_dag_audit_manifest(
        {"schema_version": "omega.dag_audit_manifest.v1", "files": bad_val_dict},
        EXPECTED_DAG_NON_DERIVATION_FILES,
    )
    assert any("missing/invalid 'files'" in e for e in errs_new8)
