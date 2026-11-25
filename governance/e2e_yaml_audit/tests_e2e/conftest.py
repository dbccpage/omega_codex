"""Session-scoped cached corpus loaders and opaque-box deliverable helpers for `tests_e2e/`."""

from __future__ import annotations

import csv
import os
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

import pytest
from audit_lib.governance_validators import (
    canonical_lean_record_path,
    canonical_rust_record_path,
)
from audit_lib.repo_discovery import (
    BUILD_SKIP_DIRS,
    canonicalize_git_case,
    discover_dag_non_derivations,
    discover_lean_files,
    git_ls_files,
    walk_non_build_files,
)
from audit_lib.yaml_fastload import (
    UTF8_BOM,
    StructuredParseError,
    batch_sha256,
    load_strict_json_object_bytes,
    load_structured_bytes,
    load_structured_file,
)


def require_deliverable(
    loaded: tuple[dict[str, Any] | None, str | None],
    label: str,
    expected_path: Path,
) -> dict[str, Any]:
    """Fail cleanly with AssertionError inside a test body if a deliverable is missing/invalid."""
    doc, err = loaded
    assert expected_path.is_file(), f"Missing deliverable {label} at {expected_path}"
    assert err is None, f"Failed to parse {label} at {expected_path}: {err}"
    assert isinstance(doc, dict), f"{label} at {expected_path} must be a YAML/JSON mapping"
    return doc


def _safe_load_optional(path: Path) -> tuple[dict[str, Any] | None, str | None]:
    if not path.is_file():
        return None, f"file does not exist: {path}"
    try:
        parsed = load_structured_file(path, reject_bom=True)
    except StructuredParseError as exc:
        return None, str(exc)
    if not isinstance(parsed, dict):
        return None, f"expected mapping, got {type(parsed).__name__}"
    return parsed, None


@pytest.fixture(scope="session")
def repo_root() -> Path:
    return Path(__file__).resolve().parents[3]


@pytest.fixture(scope="session")
def code_walk(repo_root: Path) -> tuple[list[str], int]:
    """Return `(sorted_posix_rel_paths_under_code, dir_count_incl_code_root)`."""
    return walk_non_build_files(repo_root / "code")


@pytest.fixture(scope="session")
def code_git_files(repo_root: Path) -> list[str]:
    return git_ls_files(repo_root, "code")


@pytest.fixture(scope="session")
def code_inventory_loaded(repo_root: Path) -> tuple[dict[str, Any] | None, str | None]:
    return _safe_load_optional(repo_root / "code_inventory.yaml")


@pytest.fixture(scope="session")
def code_inventory_index(
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
) -> dict[str, dict[str, Any]]:
    doc, err = code_inventory_loaded
    if doc is None or err is not None or not isinstance(doc.get("files"), list):
        return {}
    return {
        entry["rel_path"]: entry
        for entry in doc["files"]
        if isinstance(entry, dict) and isinstance(entry.get("rel_path"), str)
    }


@pytest.fixture(scope="session")
def dag_audit_manifest_loaded(repo_root: Path) -> tuple[dict[str, Any] | None, str | None]:
    return _safe_load_optional(repo_root / "dag_audit_manifest.yaml")


@pytest.fixture(scope="session")
def dag_master_extract_loaded(repo_root: Path) -> tuple[dict[str, Any] | None, str | None]:
    return _safe_load_optional(repo_root / "dag_master_extract.yaml")


@pytest.fixture(scope="session")
def dag_sources(repo_root: Path) -> dict[str, Any]:
    """Load live `dag/` JSON/TSV reference data once per session."""
    dag_json = load_structured_file(repo_root / "dag/derivation_dag.json", reject_bom=False)
    spine_json = load_structured_file(repo_root / "dag/codex_spine.json", reject_bom=False)
    wdp_json = load_structured_file(repo_root / "dag/wdp_adversarial_critiques.json", reject_bom=False)
    with (repo_root / "dag/derivation_layout.tsv").open("r", encoding="utf-8", newline="") as fh:
        layout_rows = sum(1 for _ in csv.reader(fh, delimiter="\t")) - 1
    non_deriv = discover_dag_non_derivations(repo_root)
    return {
        "dag_json": dag_json,
        "spine_json": spine_json,
        "wdp_json": wdp_json,
        "layout_rows": layout_rows,
        "non_deriv_files": non_deriv,
    }


@pytest.fixture(scope="session")
def gov_policy(repo_root: Path) -> dict[str, Any]:
    return load_structured_file(repo_root / "governance/policy.json", reject_bom=False)


@pytest.fixture(scope="session")
def gov_baseline(repo_root: Path) -> dict[str, Any]:
    return load_structured_file(repo_root / "governance/baseline.json", reject_bom=False)


@pytest.fixture(scope="session")
def rust_py_sources(repo_root: Path, code_walk: tuple[list[str], int]) -> dict[str, str]:
    """Return `{repo_rel_posix: sha256}` for all `.rs` and `.py` files in `code/`."""
    rel_files, _ = code_walk
    targets = [
        repo_root / "code" / rel
        for rel in rel_files
        if rel.endswith((".rs", ".py"))
    ]
    hashes = batch_sha256(targets, max_workers=8)
    return {p.relative_to(repo_root).as_posix(): digest for p, digest in hashes.items()}


def _batch_load_companions(
    paths: Sequence[Path],
    repo_root: Path,
    *,
    max_workers: int = 8,
) -> tuple[dict[Path, Any], dict[str, bool], list[str], dict[str, str]]:
    """Read companion files once concurrently, recording strict outer-JSON compliance and BOMs."""
    parsed_by_path: dict[Path, Any] = {}
    is_outer_json_by_rel: dict[str, bool] = {}
    bom_files: list[str] = []
    parse_errors: dict[str, str] = {}

    if not paths:
        return parsed_by_path, is_outer_json_by_rel, bom_files, parse_errors

    def _one(rp: Path) -> tuple[Path, str, bool, bool, Any, str | None]:
        rel = rp.relative_to(repo_root).as_posix()
        raw = rp.read_bytes()
        has_bom = raw.startswith(UTF8_BOM)
        try:
            doc = load_strict_json_object_bytes(raw, source_name=rel, reject_bom=False)
            return rp, rel, has_bom, True, doc, None
        except StructuredParseError:
            try:
                doc = load_structured_bytes(raw, source_name=rel, reject_bom=False)
                return rp, rel, has_bom, False, doc, None
            except StructuredParseError as exc:
                return rp, rel, has_bom, False, None, str(exc)

    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        for rp, rel, has_bom, is_json, doc, err in pool.map(_one, paths):
            if has_bom:
                bom_files.append(rel)
            is_outer_json_by_rel[rel] = is_json
            if err is not None:
                parse_errors[rel] = err
            else:
                parsed_by_path[rp] = doc

    return parsed_by_path, is_outer_json_by_rel, sorted(bom_files), parse_errors


@pytest.fixture(scope="session")
def rust_records_loaded(repo_root: Path) -> dict[str, Any]:
    """Load all `governance/rust/records/**/record.contract.score.yaml` once per session."""
    records_root = repo_root / "governance/rust/records"
    record_paths: list[Path] = []
    if records_root.is_dir():
        for dirpath, dirnames, filenames in os.walk(records_root):
            dirnames[:] = sorted(d for d in dirnames if d not in BUILD_SKIP_DIRS)
            for fn in sorted(filenames):
                if fn == "record.contract.score.yaml":
                    record_paths.append(Path(dirpath) / fn)

    parsed_by_path, is_outer_json_by_rel, raw_boms, parse_errors = _batch_load_companions(
        record_paths, repo_root, max_workers=8
    )

    by_source: dict[str, tuple[str, Any]] = {}
    for rp, doc in parsed_by_path.items():
        rel_rec = rp.relative_to(repo_root).as_posix()
        rel_src = f"code/rust/{rp.parent.relative_to(records_root).as_posix()}"
        by_source[rel_src] = (rel_rec, doc)

    non_outer_json = sorted(rel for rel, ok in is_outer_json_by_rel.items() if not ok)

    return {
        "by_source": by_source,
        "is_outer_json": is_outer_json_by_rel,
        "non_outer_json": non_outer_json,
        "parse_errors": parse_errors,
        "bom_files": raw_boms,
        "total_files": len(record_paths),
    }


@pytest.fixture(scope="session")
def lean_corpus(repo_root: Path) -> dict[str, Any]:
    """Discover all `lean4/` `.lean` and `.lean.doc.yaml` files (Git-cased) and hash `.lean` sources."""
    lean_files, doc_yamls = discover_lean_files(repo_root)
    git_lean = git_ls_files(repo_root, "lean4")
    lean_disk_paths = [repo_root / p for p in lean_files]
    hashes = batch_sha256(lean_disk_paths, max_workers=8)
    sha_by_rel: dict[str, str] = {}
    for p, digest in hashes.items():
        rel = p.relative_to(repo_root).as_posix()
        canon = canonicalize_git_case([rel], git_lean)[rel]
        sha_by_rel[canon] = digest

    return {
        "lean_files": lean_files,
        "doc_yamls": doc_yamls,
        "git_lean_all": git_lean,
        "sha_by_rel": sha_by_rel,
    }


@pytest.fixture(scope="session")
def lean_records_loaded(repo_root: Path) -> dict[str, Any]:
    """Load all `governance/lean4/**/*.contract.score.yaml` once per session."""
    gov_lean_root = repo_root / "governance/lean4"
    record_paths: list[Path] = []
    if gov_lean_root.is_dir():
        for dirpath, dirnames, filenames in os.walk(gov_lean_root):
            dirnames[:] = sorted(d for d in dirnames if d not in BUILD_SKIP_DIRS)
            for fn in sorted(filenames):
                if fn.endswith(".contract.score.yaml"):
                    record_paths.append(Path(dirpath) / fn)

    git_gov_lean_tracked = git_ls_files(repo_root, "governance/lean4")
    git_gov_lean_all = git_ls_files(repo_root, "governance/lean4", include_untracked=True)
    parsed_by_path, raw_outer_json_by_rel, bom_files, parse_errors = _batch_load_companions(
        record_paths, repo_root, max_workers=8
    )

    by_rel: dict[str, Any] = {}
    retired_by_rel: dict[str, Any] = {}
    is_outer_json: dict[str, bool] = {}
    disk_rels: list[str] = []
    for rp, doc in parsed_by_path.items():
        rel = rp.relative_to(repo_root).as_posix()
        disk_rels.append(rel)
        canon_rel = canonicalize_git_case([rel], git_gov_lean_tracked)[rel]
        is_outer_json[canon_rel] = raw_outer_json_by_rel[rel]
        if canon_rel.startswith("governance/lean4/retired/"):
            retired_by_rel[canon_rel] = doc
        else:
            by_rel[canon_rel] = doc

    non_outer_json = sorted(
        canon_rel
        for canon_rel, ok in is_outer_json.items()
        if not ok and not canon_rel.startswith("governance/lean4/retired/")
    )

    return {
        "by_rel": by_rel,
        "retired_by_rel": retired_by_rel,
        "is_outer_json": is_outer_json,
        "non_outer_json": non_outer_json,
        "disk_rels": sorted(disk_rels),
        "git_all": git_gov_lean_all,
        "parse_errors": parse_errors,
        "bom_files": bom_files,
        "total_files": len(record_paths),
    }


def expected_rust_record_rel(source_rel: str) -> str:
    res = canonical_rust_record_path(source_rel)
    assert res is not None, f"Cannot map {source_rel} to canonical Rust governance record path"
    return res


def expected_lean_record_rel(source_rel: str, sibling_set: set[str]) -> str:
    res = canonical_lean_record_path(source_rel, sibling_set.__contains__)
    assert res is not None, f"Cannot map {source_rel} to canonical Lean governance record path"
    return res
