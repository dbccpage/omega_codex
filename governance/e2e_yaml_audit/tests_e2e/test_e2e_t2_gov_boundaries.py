"""Tier 2 E2E boundary and adversarial tests for Features F6-F8 (Governance & Placement)."""

from __future__ import annotations

from pathlib import Path
from typing import Any

import pytest
from audit_lib.fixtures_factory import make_baseline, make_companion_doc, make_policy
from audit_lib.governance_validators import (
    PINNED_BOILERPLATE_SHA256,
    _current_history_entry,
    canonical_lean_record_path,
    canonical_rust_record_path,
    find_stray_rust_record_files,
    validate_companion_document,
    verify_domain_yamls_in_code,
    verify_lean_doc_yamls,
    verify_source_governance,
)
from audit_lib.repo_discovery import BUILD_SKIP_DIRS
from audit_lib.yaml_fastload import parse_structured_text, sha256_file
from tests_e2e.conftest import expected_lean_record_rel

# --- F6 Boundaries (6 tests) ---


@pytest.mark.tier2
def test_t2_f6_build_rs_19_boilerplate_vs_5_custom_split(
    repo_root: Path,
    rust_records_loaded: dict[str, Any],
) -> None:
    build_files = sorted(
        p.relative_to(repo_root).as_posix()
        for p in (repo_root / "code/rust").rglob("build.rs")
        if not any(part in BUILD_SKIP_DIRS for part in p.parts)
    )
    assert len(build_files) == 24, f"Expected 24 build.rs files, got {len(build_files)}"
    boilerplate = [p for p in build_files if sha256_file(repo_root / p) == PINNED_BOILERPLATE_SHA256]
    custom = [p for p in build_files if sha256_file(repo_root / p) != PINNED_BOILERPLATE_SHA256]
    assert len(boilerplate) == 19 and len(custom) == 5

    by_source = rust_records_loaded["by_source"]
    missing_custom = [p for p in custom if p not in by_source]
    assert missing_custom == [], f"Custom non-boilerplate build.rs missing contracts: {missing_custom}"


@pytest.mark.tier2
def test_t2_f6_cargo_toml_5_active_records_and_8_doc_without_score_intact(
    repo_root: Path,
    rust_records_loaded: dict[str, Any],
) -> None:
    by_source = rust_records_loaded["by_source"]
    cargo_records = sorted(k for k in by_source if k.endswith("/Cargo.toml"))
    assert len(cargo_records) == 5, f"Expected 5 Cargo.toml active records, got {cargo_records}"

    qp_root = repo_root / "governance/rust/records/src/quantum_physics/src"
    expected_doc_dirs = (
        "born_effect_valuation.rs",
        "born_hermitian_valuation.rs",
        "campaigns/qc_self_obstruction.rs",
        "discrete_time_stone.rs",
        "finite_wigner.rs",
        "hilbert_lift_completion.rs",
        "inner_product_uniqueness.rs",
        "u1_phase_completion.rs",
    )
    for rel_dir in expected_doc_dirs:
        doc_path = qp_root / rel_dir / "record.doc.yaml"
        assert doc_path.is_file(), f"Pre-existing record.doc.yaml missing: {doc_path}"
    all_docs = sorted(qp_root.rglob("record.doc.yaml"))
    assert len(all_docs) >= 8, f"Expected >= 8 record.doc.yaml files under quantum_physics/src, got {len(all_docs)}"
    strays = find_stray_rust_record_files(repo_root)
    assert strays == [], f"Unexpected stray files in governance/rust/records/: {strays[:10]}"


@pytest.mark.tier2
def test_t2_f6_zero_dual_location_conflicts_in_code_rust(repo_root: Path) -> None:
    legacy_in_code = sorted(
        p.relative_to(repo_root).as_posix()
        for p in (repo_root / "code/rust").rglob("*.contract.score.yaml")
        if not any(part in BUILD_SKIP_DIRS for part in p.parts)
    )
    assert legacy_in_code == [], f"Legacy *.contract.score.yaml creating dual-location conflict: {legacy_in_code}"


@pytest.mark.tier2
def test_t2_f6_support_exceptions_and_baseline_entries_honored_only_at_exact_sha(
    repo_root: Path,
    gov_policy: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    assert len(gov_baseline.get("entries", {})) == 1874

    # Verify policy.rs::floor_for semantics: matching SHA grants L1D+, mismatched SHA enforces L4D
    vt_rel = "code/rust/tests/validator_tests.rs"
    vt_exc = gov_policy.get("support_exceptions", {}).get(vt_rel)
    assert isinstance(vt_exc, dict), f"Expected {vt_rel} in policy.json support_exceptions"
    vt_bytes = (repo_root / vt_rel).read_bytes()
    vt_live_sha = sha256_file(repo_root / vt_rel)
    assert vt_live_sha != vt_exc["sha256"], (
        f"Unexpectedly matching SHA for {vt_rel}; update test fixture assumptions"
    )

    doc_l3d = make_companion_doc(
        vt_rel, vt_bytes, "Rust", level="L3", gates={"G1": "D", "G2": "C", "G3": "C", "G4": "C", "G5": "C"}
    )
    out_stale, errs_stale = verify_source_governance(
        vt_rel, vt_live_sha, "Rust", doc_l3d, canonical_rust_record_path(vt_rel) or vt_rel, gov_policy, make_baseline()
    )
    assert out_stale == "Fail" and any("below floor" in e for e in errs_stale), (
        f"Mismatched support_exception SHA must enforce L4D floor, got {(out_stale, errs_stale)}"
    )

    doc_l4d = make_companion_doc(
        vt_rel, vt_bytes, "Rust", level="L4", gates={"G1": "D", "G2": "C", "G3": "C", "G4": "C", "G5": "C"}
    )
    out_l4d, errs_l4d = verify_source_governance(
        vt_rel, vt_live_sha, "Rust", doc_l4d, canonical_rust_record_path(vt_rel) or vt_rel, gov_policy, make_baseline()
    )
    assert out_l4d == "Pass" and errs_l4d == []

    # Exact SHA match in support_exceptions grants L1D+ while still rejecting E grades
    exact_policy = make_policy({vt_rel: {"sha256": vt_live_sha, "category": "test_exception"}})
    doc_l1d = make_companion_doc(
        vt_rel, vt_bytes, "Rust", level="L1", gates={"G1": "D", "G2": "D", "G3": "D", "G4": "D", "G5": "D"}
    )
    out_match, errs_match = verify_source_governance(
        vt_rel, vt_live_sha, "Rust", doc_l1d, canonical_rust_record_path(vt_rel) or vt_rel, exact_policy, make_baseline()
    )
    assert out_match == "Pass" and errs_match == []

    doc_l1e = make_companion_doc(
        vt_rel, vt_bytes, "Rust", level="L1", gates={"G1": "D", "G2": "E", "G3": "D", "G4": "D", "G5": "D"}
    )
    out_low, errs_low = verify_source_governance(
        vt_rel, vt_live_sha, "Rust", doc_l1e, canonical_rust_record_path(vt_rel) or vt_rel, exact_policy, make_baseline()
    )
    assert out_low == "Fail" and any("below floor" in e for e in errs_low)


@pytest.mark.tier2
def test_t2_f6_no_unpaired_empty_history_or_mismatched_current_pointers(
    rust_records_loaded: dict[str, Any],
) -> None:
    by_source = rust_records_loaded["by_source"]
    assert len(by_source) >= 4702
    bad: list[str] = []
    for rec_rel, doc in by_source.values():
        ch = doc.get("contract_history") or []
        sh = doc.get("scoring_history") or []
        if not ch or not sh:
            bad.append(f"{rec_rel}: empty history")
            continue
        if doc.get("current_contract") not in {e.get("sha256") for e in ch}:
            bad.append(f"{rec_rel}: dangling current_contract")
        elif doc.get("current_contract") != ch[-1].get("sha256"):
            bad.append(f"{rec_rel}: current_contract != contract_history[-1].sha256")
        if doc.get("current_scoring") not in {e.get("sha256") for e in sh}:
            bad.append(f"{rec_rel}: dangling current_scoring")
        elif doc.get("current_scoring") != sh[-1].get("sha256"):
            bad.append(f"{rec_rel}: current_scoring != scoring_history[-1].sha256")
    assert bad == [], f"History pointer mismatches: {bad[:10]}"


@pytest.mark.tier2
def test_t2_f6_all_8_py_files_under_code_rust_have_canonical_records(
    rust_py_sources: dict[str, str],
    rust_records_loaded: dict[str, Any],
) -> None:
    py_sources = sorted(k for k in rust_py_sources if k.endswith(".py"))
    assert len(py_sources) == 8
    by_source = rust_records_loaded["by_source"]
    missing = [(p, canonical_rust_record_path(p)) for p in py_sources if p not in by_source]
    assert missing == [], f"Missing canonical records for code/rust/*.py: {missing}"


# --- F7 Boundaries (5 tests) ---


@pytest.mark.tier2
def test_t2_f7_lake_dirs_excluded_from_3651_lean_count(
    repo_root: Path,
    lean_corpus: dict[str, Any],
) -> None:
    assert len(lean_corpus["lean_files"]) == 2042
    assert not any("/.lake/" in p for p in lean_corpus["lean_files"])
    assert (repo_root / "lean4/TfqmAuth").is_dir()


@pytest.mark.tier2
def test_t2_f7_36_misfoldered_tfqm_records_resolved_to_canonical_root(
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    lean_set = set(lean_corpus["lean_files"])
    sibling_set = set(lean_corpus["git_lean_all"])
    expected_set = {expected_lean_record_rel(src, sibling_set) for src in lean_corpus["lean_files"]}
    by_rel: dict[str, Any] = lean_records_loaded["by_rel"]

    misfoldered: list[str] = []
    for rec_rel, doc in sorted(by_rel.items()):
        art = doc.get("artifact")
        if isinstance(art, str) and art in lean_set:
            expected_canon = expected_lean_record_rel(art, sibling_set)
            if rec_rel != expected_canon:
                misfoldered.append(f"{rec_rel} -> {expected_canon}")
    assert misfoldered == [], (
        f"{len(misfoldered)} mis-foldered Lean records should live at canonical path; sample: {misfoldered[:10]}"
    )

    extra_active = sorted(set(by_rel) - expected_set)
    assert extra_active == [], (
        f"{len(extra_active)} unexpected extra/duplicate active governance/lean4/ records: {extra_active[:10]}"
    )

    # Verify untracked governance/lean4/ paths on disk retain exact canonical casing
    expected_lower = {p.lower(): p for p in expected_set}
    case_mismatches = [
        (disk_rel, expected_lower[disk_rel.lower()])
        for disk_rel in lean_records_loaded["disk_rels"]
        if not disk_rel.startswith("governance/lean4/retired/")
        and disk_rel.lower() in expected_lower
        and disk_rel != expected_lower[disk_rel.lower()]
    ]
    assert case_mismatches == [], f"NTFS/untracked case mismatches in governance/lean4/: {case_mismatches[:10]}"
    assert lean_records_loaded["non_outer_json"] == [], (
        f"Non-JSON outer YAML Lean companions: {lean_records_loaded['non_outer_json'][:5]}"
    )


@pytest.mark.tier2
def test_t2_f7_7_absent_subject_lean_records_retired_or_accounted(
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    lean_set = set(lean_corpus["lean_files"])
    by_rel: dict[str, Any] = lean_records_loaded["by_rel"]
    retired_by_rel: dict[str, Any] = lean_records_loaded["retired_by_rel"]

    absent_7_paths = (
        "governance/lean4/tfqm/ClassicalActionCounterexamples.contract.score.yaml",
        "governance/lean4/tfqm/ExactRatBasic.contract.score.yaml",
        "governance/lean4/tfqm/FiniteObstructionTwoComplexes.contract.score.yaml",
        "governance/lean4/tfqm/Imported/LegacyTopLevel/Level20AutopoieticCohomology.contract.score.yaml",
        "governance/lean4/tfqm/lakefile.contract.score.yaml",
        "governance/lean4/tfqm/MubPrimePowerOddCharacteristic.contract.score.yaml",
        "governance/lean4/tfqm/TwoMarkCoboundary.contract.score.yaml",
    )
    unretired_7 = [p for p in absent_7_paths if p in by_rel]
    assert unretired_7 == [], (
        f"{len(unretired_7)} pre-existing absent-subject Lean records remain unretired: {unretired_7}"
    )

    dangling: list[str] = []
    for rec_rel, doc in sorted(by_rel.items()):
        art = doc.get("artifact")
        if isinstance(art, str) and art not in lean_set:
            dangling.append(f"{rec_rel} (artifact={art})")
    assert dangling == [], (
        f"{len(dangling)} active governance/lean4/ records point to absent .lean files: {dangling[:10]}"
    )

    for ret_rel, ret_doc in sorted(retired_by_rel.items()):
        errs = validate_companion_document(
            ret_doc,
            ret_rel,
            require_all_history_hashes=True,
            require_json_raw_utf8=False,
            require_tail_pointers=False,
        )
        assert errs == [], f"Retired Lean record {ret_rel} invalid: {errs[:5]}"


@pytest.mark.tier2
def test_t2_f7_50_legacy_lean_records_preserve_legacy_history_and_upgrade_or_baseline(
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    by_rel: dict[str, Any] = lean_records_loaded["by_rel"]
    sha_by_rel: dict[str, str] = lean_corpus["sha_by_rel"]
    baseline_entries = gov_baseline.get("entries", {})
    ungrandfathered_legacy: list[str] = []
    for rec_rel, doc in sorted(by_rel.items()):
        cur_entry = _current_history_entry(doc, "scoring_history", "current_scoring")
        if cur_entry is None:
            ungrandfathered_legacy.append(rec_rel)
            continue
        cur_score = parse_structured_text(cur_entry.get("raw_utf8", ""), source_name=rec_rel)
        if not isinstance(cur_score, dict) or cur_score.get("schema_version") != "2.0.0":
            art = doc.get("artifact")
            cur_sha = sha_by_rel.get(art)
            base = baseline_entries.get(art, {})
            if not (cur_sha and base.get("sha256") == cur_sha):
                ungrandfathered_legacy.append(rec_rel)
    assert ungrandfathered_legacy == [], (
        f"Un-grandfathered legacy Lean records must be upgraded to 2.0.0: {ungrandfathered_legacy[:10]}"
    )


@pytest.mark.tier2
def test_t2_f7_zero_stem_collisions_or_collision_disambiguation_followed(
    lean_corpus: dict[str, Any],
) -> None:
    git_all = set(lean_corpus["git_lean_all"])
    collisions = [
        p
        for p in lean_corpus["lean_files"]
        if p.startswith("lean4/")
        and canonical_lean_record_path(p, git_all.__contains__)
        != f"governance/lean4/{p[len('lean4/'): -len('.lean')]}.contract.score.yaml"
    ]
    assert collisions == [], f"Unexpected Lean/Rust/Py stem collisions in lean4/: {collisions}"


# --- F8 Boundaries (5 tests) ---


@pytest.mark.tier2
def test_t2_f8_9_poison_domain_fixtures_preserved_intact(repo_root: Path) -> None:
    poison_dir = repo_root / "code/rust/core/contracts/fixtures/v1/poison"
    yamls = sorted(poison_dir.glob("*.yaml"))
    assert len(yamls) == 9, f"Expected 9 poison domain YAMLs, got {len(yamls)}"


@pytest.mark.tier2
def test_t2_f8_04_actions_contracts_and_nf_bcnf_preserved(repo_root: Path) -> None:
    actions = repo_root / "code/rust/core/contracts/corpus/contract_canonical_definitions/04_actions_contracts.yaml"
    nf_bcnf = repo_root / "code/rust/autop/auto_p/contracts/nf.classical.bcnf.yaml"
    assert actions.is_file() and nf_bcnf.is_file()
    _, errs = verify_domain_yamls_in_code(repo_root)
    assert errs == []


@pytest.mark.tier2
def test_t2_f8_7_orphan_lean_doc_yamls_identified_without_silent_loss(
    lean_corpus: dict[str, Any],
) -> None:
    total, _, orphans = verify_lean_doc_yamls(lean_corpus["doc_yamls"], lean_corpus["lean_files"])
    assert total == 123
    expected_orphans = sorted(
        [
            "governance/lean4/Tfqm/BornHermitianTraceRepresentation.lean.doc.yaml",
            "governance/lean4/Tfqm/BornLinearExtension.lean.doc.yaml",
            "governance/lean4/Tfqm/QcConcatenation.lean.doc.yaml",
            "governance/lean4/Tfqm/QcEntropySink.lean.doc.yaml",
            "governance/lean4/Tfqm/QcRepairQueue.lean.doc.yaml",
            "governance/lean4/Tfqm/QcSelfObstruction.lean.doc.yaml",
            "governance/lean4/Tfqm/lakefile.lean.doc.yaml",
        ]
    )
    assert orphans == expected_orphans


@pytest.mark.tier2
def test_t2_f8_governance_rust_scripts_and_manifests_not_displaced(repo_root: Path) -> None:
    for root_script in ("make_contract.py", "index_records.py", "migrate_records.py"):
        assert (repo_root / "governance/rust" / root_script).is_file()
        assert not (repo_root / "governance/rust/records" / root_script).exists()
    assert (repo_root / "governance/rust/manifests/full_migration_manifest.json").is_file()


@pytest.mark.tier2
def test_t2_f8_no_bom_in_governance_contract_yamls(
    rust_records_loaded: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    assert rust_records_loaded["bom_files"] == [], (
        f"UTF-8 BOM found in Rust governance YAMLs: {rust_records_loaded['bom_files'][:5]}"
    )
    assert lean_records_loaded["bom_files"] == [], (
        f"UTF-8 BOM found in Lean governance YAMLs: {lean_records_loaded['bom_files'][:5]}"
    )
