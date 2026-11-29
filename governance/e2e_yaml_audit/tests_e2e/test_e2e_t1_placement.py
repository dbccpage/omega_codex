"""Tier 1 E2E tests for Feature F8: YAML Placement Integrity & Domain YAML Preservation."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
from audit_lib.governance_validators import (
    find_stray_score_yamls,
    verify_domain_yamls_in_code,
    verify_lean_doc_yamls,
)


@pytest.mark.tier1
def test_f8_zero_score_yamls_inside_code_and_lean4(repo_root: Path) -> None:
    strays = find_stray_score_yamls(repo_root)
    assert strays == [], f"Stray *.contract.score.yaml inside code/ or lean4/: {strays}"


@pytest.mark.tier1
def test_f8_569_domain_yamls_preserved_and_parse_cleanly(repo_root: Path) -> None:
    count, errs = verify_domain_yamls_in_code(repo_root)
    assert count == 569, f"Expected 569 domain YAMLs in code/, found {count}"
    assert errs == [], f"Domain YAML parse/placement errors: {errs}"


@pytest.mark.tier1
def test_f8_contracts_pfp_canonical_corpus_intact_and_duplicate_removed(repo_root: Path) -> None:
    core_dir = repo_root / "code/rust/core/contracts/corpus/contracts_pfp"
    proto_dir = repo_root / "code/rust/src/protocol/contracts_pfp"
    assert core_dir.is_dir()
    assert not proto_dir.exists()

    core_yamls = sorted(p.name for p in core_dir.glob("*.yaml"))
    assert len(core_yamls) == 132
    assert (core_dir / "UNCONTRACTED.md").is_file()


@pytest.mark.tier1
def test_f8_governance_rust_directory_layout_intact(repo_root: Path) -> None:
    gov_rust = repo_root / "governance/rust"
    for required_file in (
        "README.md",
        "make_contract.py",
        "index_records.py",
        "migrate_records.py",
        "consolidate_records.py",
        "refresh_verified_bindings.py",
        "test_index_records.py",
    ):
        assert (gov_rust / required_file).is_file(), f"Missing governance/rust/{required_file}"
    for required_dir in ("records/src", "records/tests", "retired", "history", "manifests"):
        assert (gov_rust / required_dir).is_dir(), f"Missing governance/rust/{required_dir}"


@pytest.mark.tier1
def test_f8_123_lean_doc_yamls_explicitly_accounted(lean_corpus: dict[str, Any]) -> None:
    doc_yamls: list[str] = lean_corpus["doc_yamls"]
    lean_files: list[str] = lean_corpus["lean_files"]
    assert all(path.startswith("governance/lean4/") for path in doc_yamls)
    total, matched, orphans = verify_lean_doc_yamls(doc_yamls, lean_files)
    assert total == 123, f"Expected 123 *.lean.doc.yaml files, got {total}"
    assert len(matched) == 116, f"Expected 116 matched doc YAMLs, got {len(matched)}"
    assert len(orphans) == 7, f"Expected 7 documented orphan doc YAMLs, got {len(orphans)}: {orphans}"
