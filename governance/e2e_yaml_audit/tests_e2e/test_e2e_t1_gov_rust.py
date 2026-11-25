"""Tier 1 E2E tests for Feature F6: Governance Rust & Python Score Contracts."""

from __future__ import annotations

import os
from pathlib import Path
from typing import Any

import pytest

from audit_lib.governance_validators import (
    find_stray_rust_record_files,
    validate_companion_document,
    verify_source_governance,
)
from audit_lib.repo_discovery import BUILD_SKIP_DIRS
from tests_e2e.conftest import expected_rust_record_rel


@pytest.mark.tier1
def test_f6_policy_and_baseline_valid_on_disk(
    gov_policy: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    assert gov_policy.get("schema_version") == "tfqm.governance-policy.v1"
    assert gov_policy.get("floor", {}).get("min_level") == "L4"
    assert gov_policy.get("floor", {}).get("min_grade") == "D"
    assert len(gov_policy.get("support_exceptions", {})) >= 100

    assert gov_baseline.get("schema_version") == "tfqm.governance-baseline.v1"
    entries = gov_baseline.get("entries", {})
    assert len(entries) >= 1800


@pytest.mark.tier1
def test_f6_retired_573_layout_intact(repo_root: Path) -> None:
    retired_root = repo_root / "governance/rust/retired"
    assert retired_root.is_dir(), "Missing governance/rust/retired/"
    counts: dict[str, int] = {}
    for sub in ("absent_subjects", "duplicate_siblings", "pr516_recovered"):
        sub_dir = retired_root / sub
        assert sub_dir.is_dir(), f"Missing retired subdir {sub_dir}"
        total = 0
        for _, dirnames, filenames in os.walk(sub_dir):
            dirnames[:] = [d for d in dirnames if d not in BUILD_SKIP_DIRS]
            total += sum(1 for fn in filenames if fn.endswith(".yaml"))
        counts[sub] = total
    assert counts["absent_subjects"] == 217
    assert counts["duplicate_siblings"] == 3
    assert counts["pr516_recovered"] == 353
    assert sum(counts.values()) == 573


@pytest.mark.tier1
def test_f6_100pct_coverage_4756_rs_plus_8_py(
    rust_py_sources: dict[str, str],
    rust_records_loaded: dict[str, Any],
) -> None:
    assert len(rust_py_sources) == 4696, f"Expected 4696 (.rs + .py) sources, got {len(rust_py_sources)}"
    by_source = rust_records_loaded["by_source"]
    missing = [
        (src, expected_rust_record_rel(src))
        for src in sorted(rust_py_sources)
        if src not in by_source
    ]
    assert missing == [], (
        f"Missing {len(missing)} Rust/Python governance contracts; sample: {missing[:10]}"
    )


@pytest.mark.tier1
def test_f6_all_rust_records_valid_envelope_and_sha256_history(
    rust_py_sources: dict[str, str],
    rust_records_loaded: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    assert rust_records_loaded["parse_errors"] == {}, (
        f"Parse errors: {list(rust_records_loaded['parse_errors'].items())[:5]}"
    )
    assert rust_records_loaded["non_outer_json"] == [], (
        f"Non-JSON outer YAML Rust companions: {rust_records_loaded['non_outer_json'][:5]}"
    )
    by_source = rust_records_loaded["by_source"]
    assert len(by_source) >= 4696, (
        f"Incomplete Rust/Python coverage: {len(by_source)} < 4696"
    )
    baseline_entries = gov_baseline.get("entries", {})
    is_outer_json = rust_records_loaded["is_outer_json"]
    all_errors: list[str] = []
    for src in sorted(rust_py_sources):
        pair = by_source.get(src)
        if pair is None:
            all_errors.append(f"missing record for {src}")
            continue
        rec_rel, doc = pair
        base_rec = baseline_entries.get(src)
        is_gf = isinstance(base_rec, dict) and base_rec.get("sha256") == rust_py_sources[src]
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
    assert all_errors == [], f"Envelope/history errors ({len(all_errors)}): {all_errors[:10]}"


@pytest.mark.tier1
def test_f6_all_rust_records_scoring_v2_and_floor_precedence(
    rust_py_sources: dict[str, str],
    rust_records_loaded: dict[str, Any],
    gov_policy: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    by_source = rust_records_loaded["by_source"]
    failures: list[str] = []
    for src, src_sha in sorted(rust_py_sources.items()):
        lang = "Rust" if src.endswith(".rs") else "Python"
        pair = by_source.get(src)
        rec_rel = pair[0] if pair else expected_rust_record_rel(src)
        doc = pair[1] if pair else None
        outcome, errs = verify_source_governance(
            src,
            src_sha,
            lang,
            doc,
            rec_rel,
            gov_policy,
            gov_baseline,
        )
        if outcome == "Fail":
            failures.extend(errs)
    assert failures == [], f"Rust/Py governance failures ({len(failures)}): {failures[:10]}"


@pytest.mark.tier1
def test_f6_existing_400_rust_records_preserved_and_non_empty(
    repo_root: Path,
    rust_records_loaded: dict[str, Any],
) -> None:
    assert rust_records_loaded["total_files"] >= 400
    assert rust_records_loaded["parse_errors"] == {}
    assert rust_records_loaded["non_outer_json"] == [], (
        f"Non-JSON outer YAML Rust companions: {rust_records_loaded['non_outer_json'][:5]}"
    )
    assert find_stray_rust_record_files(repo_root) == []
    by_source = rust_records_loaded["by_source"]
    sample_key = "code/rust/src/auth_incompleteness/carrier_candidates.rs"
    assert sample_key in by_source
    rec_rel, doc = by_source[sample_key]
    assert validate_companion_document(
        doc,
        rec_rel,
        source_is_outer_json=rust_records_loaded["is_outer_json"].get(rec_rel),
    ) == []
    assert len(doc["contract_history"]) >= 3
    assert len(doc["scoring_history"]) >= 3
