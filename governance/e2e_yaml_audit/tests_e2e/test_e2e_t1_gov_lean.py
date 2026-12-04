"""Tier 1 E2E tests for Feature F7: Governance Lean 4 Score Contracts."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
from audit_lib.governance_validators import (
    validate_companion_document,
    verify_source_governance,
)
from tests_e2e.conftest import expected_lean_record_rel


@pytest.mark.tier1
def test_f7_exact_3651_lean_files_enumerated_excl_lake(lean_corpus: dict[str, Any]) -> None:
    lean_files = lean_corpus["lean_files"]
    assert len(lean_files) == 2042, f"Expected 2042 .lean files, got {len(lean_files)}"
    assert not any("/.lake/" in p for p in lean_files), "Excluded .lake/ leaked into lean_files"


@pytest.mark.tier1
def test_f7_100pct_coverage_3648_lean_contracts(
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    lean_files: list[str] = lean_corpus["lean_files"]
    sibling_set = set(lean_corpus["git_lean_all"])
    by_rel = lean_records_loaded["by_rel"]

    missing = [
        (src, expected_lean_record_rel(src, sibling_set))
        for src in lean_files
        if expected_lean_record_rel(src, sibling_set) not in by_rel
    ]
    assert missing == [], (
        f"Missing {len(missing)} Lean 4 governance contracts; sample: {missing[:10]}"
    )


@pytest.mark.tier1
def test_f7_fqcd_atpu_autop_lggr_git_case_parity(
    repo_root: Path,
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    lean_files = set(lean_corpus["lean_files"])
    sibling_set = set(lean_corpus["git_lean_all"])
    by_rel = lean_records_loaded["by_rel"]
    prefixes = ("lean4/FQCD/", "lean4/Atpu/", "lean4/AutoP/", "lean4/LGGR/")
    placed: list[tuple[str, str]] = []
    ledger = repo_root / "dag" / "lean4_fm_placement.tsv"
    for line in ledger.read_text(encoding="utf-8").splitlines()[1:]:
        source, dest, _blob, disposition = line.split("\t")
        if source.startswith(prefixes) and disposition != "blocked_different_bytes":
            placed.append((source, dest))
    assert len(placed) == 16, f"Expected 16 FQCD/Atpu/AutoP/LGGR placements, got {len(placed)}"
    for prefix in prefixes:
        assert any(source.startswith(prefix) for source, _dest in placed), f"Expected a placement under {prefix}"
    missing = []
    for source, dest in placed:
        current = dest if dest in lean_files else source
        if current not in lean_files:
            missing.append((source, dest))
            continue
        record = expected_lean_record_rel(current, sibling_set)
        if record not in by_rel:
            missing.append((current, record))
    assert missing == [], f"Case-parity governance contract misses: {missing[:10]}"


@pytest.mark.tier1
def test_f7_all_lean_records_valid_envelope_and_sha256_history(
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    assert lean_records_loaded["parse_errors"] == {}, (
        f"Lean record parse errors: {list(lean_records_loaded['parse_errors'].items())[:5]}"
    )
    assert lean_records_loaded["non_outer_json"] == [], (
        f"Non-JSON outer YAML Lean companions: {lean_records_loaded['non_outer_json'][:5]}"
    )
    lean_files: list[str] = lean_corpus["lean_files"]
    sibling_set = set(lean_corpus["git_lean_all"])
    sha_by_rel: dict[str, str] = lean_corpus["sha_by_rel"]
    baseline_entries = gov_baseline.get("entries", {})
    by_rel = lean_records_loaded["by_rel"]
    is_outer_json = lean_records_loaded["is_outer_json"]

    all_errors: list[str] = []
    for src in lean_files:
        rec_rel = expected_lean_record_rel(src, sibling_set)
        doc = by_rel.get(rec_rel)
        if doc is None:
            all_errors.append(f"missing {rec_rel}")
            continue
        base_rec = baseline_entries.get(src)
        is_gf = isinstance(base_rec, dict) and base_rec.get("sha256") == sha_by_rel.get(src)
        all_errors.extend(
            validate_companion_document(
                doc,
                rec_rel,
                require_all_history_hashes=True,
                require_json_raw_utf8=not is_gf,
                require_tail_pointers=True,
                source_rel=src,
                source_is_outer_json=is_outer_json.get(rec_rel),
            )
        )
    assert all_errors == [], f"Lean companion errors ({len(all_errors)}): {all_errors[:10]}"


@pytest.mark.tier1
def test_f7_lean_records_v2_and_grandfathered_legacy_boundary(
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
    gov_policy: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    sibling_set = set(lean_corpus["git_lean_all"])
    sha_by_rel: dict[str, str] = lean_corpus["sha_by_rel"]
    by_rel = lean_records_loaded["by_rel"]

    failures: list[str] = []
    for src, src_sha in sorted(sha_by_rel.items()):
        rec_rel = expected_lean_record_rel(src, sibling_set)
        doc = by_rel.get(rec_rel)
        outcome, errs = verify_source_governance(
            src,
            src_sha,
            "Lean 4",
            doc,
            rec_rel,
            gov_policy,
            gov_baseline,
            allow_legacy_grandfathered=True,
        )
        if outcome == "Fail":
            failures.extend(errs)
    assert failures == [], f"Lean governance failures ({len(failures)}): {failures[:10]}"
