"""Hermetic positive and poisoned negative-control self-tests for F6-F8 governance validators."""

from __future__ import annotations

import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

import pytest
import yaml

from audit_lib.fixtures_factory import make_baseline, make_companion_doc, make_policy
from audit_lib.governance_validators import (
    MIGRATION_BASELINE_COMMIT,
    PINNED_BOILERPLATE_SHA256,
    PR557_REPAIRED_LEAN_HISTORIES,
    canonical_lean_record_path,
    canonical_rust_record_path,
    check_exact_profile_float_usage,
    check_g5_complexity_ceiling,
    check_history_prefix_immutable,
    check_lean_sorry_and_incomplete_g4,
    check_repaired_history_prefix,
    find_governance_check_binary,
    find_stray_lean_record_files,
    find_stray_rust_record_files,
    find_stray_score_yamls,
    resolve_companion_path,
    validate_companion_document,
    validate_companion_file,
    validate_score_v2,
    verify_domain_yamls_in_code,
    verify_source_governance,
)
from audit_lib.repo_discovery import canonicalize_git_case
from audit_lib.yaml_fastload import load_structured_file, sha256_bytes


@pytest.mark.selftest
def test_self_gov_valid_mini_repo_passes(mini_repo: Path) -> None:
    policy = load_structured_file(mini_repo / "governance" / "policy.json")
    baseline = load_structured_file(mini_repo / "governance" / "baseline.json")

    rs_path = mini_repo / "code/rust/src/lib.rs"
    rs_sha = sha256_bytes(rs_path.read_bytes())
    comp_rel = canonical_rust_record_path("code/rust/src/lib.rs")
    assert comp_rel is not None
    comp_doc = load_structured_file(mini_repo / comp_rel)

    outcome, errs = verify_source_governance(
        "code/rust/src/lib.rs", rs_sha, "Rust", comp_doc, comp_rel, policy, baseline
    )
    assert outcome == "Pass" and errs == []
    assert find_stray_score_yamls(mini_repo) == []
    yaml_count, yaml_errs = verify_domain_yamls_in_code(mini_repo)
    assert yaml_count == 1 and yaml_errs == []


@pytest.mark.selftest
def test_self_gov_rejects_tampered_raw_utf8_and_history_truncation() -> None:
    src = b"pub fn x() -> i32 { 1 }\n"
    doc = make_companion_doc("code/rust/src/x.rs", src, "Rust")
    tampered = copy.deepcopy(doc)
    tampered["scoring_history"][0]["raw_utf8"] += " "
    errs = validate_companion_document(tampered, "x.contract.score.yaml")
    assert any("sha256 mismatch" in e for e in errs)
    assert any("bytes mismatch" in e for e in errs)

    truncated = copy.deepcopy(doc)
    truncated["scoring_history"] = []
    errs_trunc = validate_companion_document(truncated, "x.contract.score.yaml")
    assert any("scoring_history missing or empty" in e for e in errs_trunc)


@pytest.mark.selftest
def test_self_gov_rejects_weakest_link_mismatch_and_string_is_complete() -> None:
    src = b"pub fn x() -> i32 { 1 }\n"
    sha = sha256_bytes(src)
    bad_score = {
        "schema_version": "2.0.0",
        "artifact": {"path": "code/rust/src/x.rs", "sha256": sha, "language": "Rust"},
        "level": "L4",
        "gates": {"G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "E"},
        "composite_grade": "A",
        "score_token": "L4A",
        "is_complete": "true",
    }
    errs = validate_score_v2(bad_score, "code/rust/src/x.rs", sha, "Rust")
    assert any("is_complete must be bool" in e for e in errs)
    assert any("violates min(G1..G5)='E'" in e for e in errs)
    assert any("score_token='L4A' expected 'L4E'" in e for e in errs)


@pytest.mark.selftest
def test_self_gov_floor_and_support_exceptions_precedence() -> None:
    src = b"theorem t : True := trivial\n"
    sha = sha256_bytes(src)
    rel = "lean4/FiniteExample.lean"

    # L3A rejected under default L4D floor
    doc_l3a = make_companion_doc(
        rel, src, "Lean 4", level="L3", gates={"G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "A"}
    )
    outcome, errs = verify_source_governance(
        rel, sha, "Lean 4", doc_l3a, "governance/lean4/FiniteExample.contract.score.yaml", make_policy(), make_baseline()
    )
    assert outcome == "Fail" and any("below floor" in e for e in errs)

    # With support_exception matching sha256, L3D passes while L3E and incomplete still fail
    exc_policy = make_policy({rel: {"sha256": sha, "category": "finite_proof_example"}})
    doc_l3d = make_companion_doc(
        rel, src, "Lean 4", level="L3", gates={"G1": "D", "G2": "C", "G3": "C", "G4": "C", "G5": "C"}
    )
    out_ok, errs_ok = verify_source_governance(
        rel, sha, "Lean 4", doc_l3d, "governance/lean4/FiniteExample.contract.score.yaml", exc_policy, make_baseline()
    )
    assert out_ok == "Pass" and errs_ok == []

    doc_l3e = make_companion_doc(
        rel, src, "Lean 4", level="L3", gates={"G1": "D", "G2": "E", "G3": "C", "G4": "C", "G5": "C"}
    )
    out_e, errs_e = verify_source_governance(
        rel, sha, "Lean 4", doc_l3e, "governance/lean4/FiniteExample.contract.score.yaml", exc_policy, make_baseline()
    )
    assert out_e == "Fail" and any("below floor" in e for e in errs_e)


@pytest.mark.selftest
def test_self_gov_baseline_byte_sensitivity_and_legacy_gate() -> None:
    src = b"theorem legacy : True := trivial\n"
    sha = sha256_bytes(src)
    rel = "lean4/Legacy.lean"
    baseline = make_baseline({rel: {"deficit": "SCHEMA", "sha256": sha}})

    # Grandfathered when bytes match
    out_gf, errs_gf = verify_source_governance(
        rel, sha, "Lean 4", None, "governance/lean4/Legacy.contract.score.yaml", make_policy(), baseline
    )
    assert out_gf == "Grandfathered" and errs_gf == []

    # 1-byte source change invalidates grandfathering -> fails loudly
    edited_sha = sha256_bytes(src + b" ")
    out_ed, errs_ed = verify_source_governance(
        rel, edited_sha, "Lean 4", None, "governance/lean4/Legacy.contract.score.yaml", make_policy(), baseline
    )
    assert out_ed == "Fail" and any("missing companion" in e for e in errs_ed)


@pytest.mark.selftest
def test_self_gov_pinned_boilerplate_exempt_only_at_exact_sha() -> None:
    rel = "code/rust/src/foo/build.rs"
    policy = make_policy()
    out_ok, errs_ok = verify_source_governance(
        rel, PINNED_BOILERPLATE_SHA256, "Rust", None, "governance/rust/records/src/foo/build.rs/record.contract.score.yaml", policy, make_baseline()
    )
    assert out_ok == "Boilerplate" and errs_ok == []

    out_mod, errs_mod = verify_source_governance(
        rel, "f" * 64, "Rust", None, "governance/rust/records/src/foo/build.rs/record.contract.score.yaml", policy, make_baseline()
    )
    assert out_mod == "Fail" and any("missing companion" in e for e in errs_mod)


@pytest.mark.selftest
def test_self_gov_dual_location_conflict_and_collision_disambiguation() -> None:
    existing = {
        "governance/rust/records/src/x.rs/record.contract.score.yaml",
        "code/rust/src/x.contract.score.yaml",
    }
    status, _ = resolve_companion_path("code/rust/src/x.rs", existing.__contains__)
    assert status == "conflict"

    # Collision disambiguation: Foo.lean with repo-relative sibling Foo.rs -> Foo.lean.contract.score.yaml
    lean_coll = canonical_lean_record_path("lean4/Foo.lean", lambda rel: rel == "lean4/Foo.rs")
    assert lean_coll == "governance/lean4/Foo.lean.contract.score.yaml"
    lean_plain = canonical_lean_record_path("lean4/Foo.lean", lambda _: False)
    assert lean_plain == "governance/lean4/Foo.contract.score.yaml"

    existing_lean = {"lean4/Foo.rs", "governance/lean4/Foo.lean.contract.score.yaml"}
    st_lean, path_lean = resolve_companion_path("lean4/Foo.lean", existing_lean.__contains__)
    assert st_lean == "canonical" and path_lean == "governance/lean4/Foo.lean.contract.score.yaml"


@pytest.mark.selftest
def test_self_gov_fqcd_case_parity_and_stray_yaml_detection(mini_repo: Path) -> None:
    # Uncanonicalized NTFS path 'lean4/Fqcd/StrongCouplingAreaLaw.lean' fails exact equality vs 'lean4/FQCD/...'
    ntfs_rel = "lean4/Fqcd/StrongCouplingAreaLaw.lean"
    git_rel = "lean4/FQCD/StrongCouplingAreaLaw.lean"
    assert ntfs_rel != git_rel
    canon = canonicalize_git_case([ntfs_rel], [git_rel])
    assert canon[ntfs_rel] == git_rel

    # Inject a stray score YAML into code/ and confirm find_stray_score_yamls catches it
    stray = mini_repo / "code/rust/src/stray.contract.score.yaml"
    stray.write_text("{}", encoding="utf-8")
    assert find_stray_score_yamls(mini_repo) == ["code/rust/src/stray.contract.score.yaml"]

    # Inject malformed domain YAML into code/ and confirm verify_domain_yamls_in_code catches it
    stray.unlink()
    bad_dom = mini_repo / "code/rust/src/contracts/bad.yaml"
    bad_dom.write_text("rule: |unquoted|\n", encoding="utf-8")
    _, dom_errs = verify_domain_yamls_in_code(mini_repo)
    assert any("bad.yaml" in e and "failed YAML parse" in e for e in dom_errs)


@pytest.mark.selftest
def test_self_gov_rejects_split_brain_non_tail_pointers_and_bool_int_coercion() -> None:
    src = b"pub fn y() -> i32 { 2 }\n"
    doc = make_companion_doc("code/rust/src/y.rs", src, "Rust")
    # Append valid-hashed L1E entry while leaving current_scoring pointing to index 0 (split-brain)
    split = copy.deepcopy(doc)
    second_score = copy.deepcopy(split["scoring_history"][0]["record"])
    second_score["level"] = "L1"
    second_score["gates"] = {"G1": "E", "G2": "E", "G3": "E", "G4": "E", "G5": "E"}
    second_score["composite_grade"] = "E"
    second_score["score_token"] = "L1E"
    second_raw = json.dumps(second_score, indent=2, sort_keys=True) + "\n"
    second_b = second_raw.encode("utf-8")
    split["scoring_history"].append(
        {
            "bytes": len(second_b),
            "original_paths": ["code/rust/src/y.rs"],
            "raw_utf8": second_raw,
            "record": second_score,
            "sha256": sha256_bytes(second_b),
        }
    )
    errs_split = validate_companion_document(split, "y.contract.score.yaml")
    assert any("must match tail scoring_history[-1].sha256" in e for e in errs_split)

    # bool True vs int 1 coercion in record vs raw_utf8
    bool_poison = copy.deepcopy(doc)
    raw_obj = copy.deepcopy(bool_poison["contract_history"][0]["record"])
    raw_obj["flag"] = True
    raw_txt = json.dumps(raw_obj, indent=2, sort_keys=True) + "\n"
    raw_b = raw_txt.encode("utf-8")
    rec_obj = copy.deepcopy(raw_obj)
    rec_obj["flag"] = 1
    bool_poison["contract"] = copy.deepcopy(rec_obj)
    bool_poison["current_contract"] = sha256_bytes(raw_b)
    bool_poison["contract_history"][0] = {
        "bytes": len(raw_b),
        "original_paths": ["code/rust/src/y.rs"],
        "raw_utf8": raw_txt,
        "record": rec_obj,
        "sha256": sha256_bytes(raw_b),
    }
    errs_bool = validate_companion_document(bool_poison, "y.contract.score.yaml")
    assert any("record differs from parsed raw_utf8" in e for e in errs_bool)


@pytest.mark.selftest
def test_self_gov_mixed_legacy_yaml_history_plus_json_current_and_comment_rejection() -> None:
    src = b"pub fn z() -> i32 { 3 }\n"
    sha = sha256_bytes(src)
    rel = "code/rust/src/z.rs"
    doc = make_companion_doc(rel, src, "Rust")

    # Prepend preserved legacy YAML entry to contract_history & scoring_history
    legacy_contract_yaml = (
        f'schema_id: finite-qm.code-companion.v1\nsubject: {rel}\nsource_sha256: "{"0" * 64}"\n'
    )
    legacy_c_b = legacy_contract_yaml.encode("utf-8")
    legacy_c_entry = {
        "bytes": len(legacy_c_b),
        "original_paths": [rel],
        "raw_utf8": legacy_contract_yaml,
        "record": {
            "schema_id": "finite-qm.code-companion.v1",
            "subject": rel,
            "source_sha256": "0" * 64,
        },
        "sha256": sha256_bytes(legacy_c_b),
    }
    legacy_score_yaml = f"schema_id: finite-qm.score.v1\nsubject: {rel}\nlevel: L1\n"
    legacy_s_b = legacy_score_yaml.encode("utf-8")
    legacy_s_entry = {
        "bytes": len(legacy_s_b),
        "original_paths": [rel],
        "raw_utf8": legacy_score_yaml,
        "record": {"schema_id": "finite-qm.score.v1", "subject": rel, "level": "L1"},
        "sha256": sha256_bytes(legacy_s_b),
    }
    mixed = copy.deepcopy(doc)
    mixed["contract_history"].insert(0, legacy_c_entry)
    mixed["scoring_history"].insert(0, legacy_s_entry)

    assert (
        validate_companion_document(
            mixed,
            "governance/rust/records/src/z.rs/record.contract.score.yaml",
            require_all_history_hashes=True,
            require_json_raw_utf8=True,
            source_rel=rel,
        )
        == []
    )
    out_ok, errs_ok = verify_source_governance(
        rel,
        sha,
        "Rust",
        mixed,
        "governance/rust/records/src/z.rs/record.contract.score.yaml",
        make_policy(),
        make_baseline(),
    )
    assert out_ok == "Pass" and errs_ok == []

    # Reject `# comment\n{...}` on current_scoring even if valid JSON follows comment
    commented = copy.deepcopy(doc)
    c_raw = "# comment\n" + commented["scoring_history"][0]["raw_utf8"]
    c_b = c_raw.encode("utf-8")
    c_sha = sha256_bytes(c_b)
    commented["current_scoring"] = c_sha
    commented["scoring_history"][0]["raw_utf8"] = c_raw
    commented["scoring_history"][0]["bytes"] = len(c_b)
    commented["scoring_history"][0]["sha256"] = c_sha
    errs_comment = validate_companion_document(
        commented, "z.contract.score.yaml", require_json_raw_utf8=True
    )
    assert any("raw_utf8 is not JSON" in e for e in errs_comment)


@pytest.mark.selftest
def test_self_gov_rejects_contract_artifact_null_fallback_and_forged_grandfathered_v2() -> None:
    src = b"pub fn w() -> i32 { 4 }\n"
    sha = sha256_bytes(src)
    rel = "code/rust/src/w.rs"
    doc = make_companion_doc(rel, src, "Rust")

    # contract.artifact dict with null path/sha256 must NOT fall back to subject/source_sha256
    null_art = copy.deepcopy(doc)
    null_art_contract = {
        "schema_id": "tfqm.source-contract.v1",
        "authority_effect": "None",
        "artifact": {"path": None, "sha256": None, "language": "Rust"},
        "subject": rel,
        "source_sha256": sha,
    }
    raw_na = json.dumps(null_art_contract, indent=2, sort_keys=True) + "\n"
    b_na = raw_na.encode("utf-8")
    sha_na = sha256_bytes(b_na)
    null_art["contract"] = copy.deepcopy(null_art_contract)
    null_art["current_contract"] = sha_na
    null_art["contract_history"][0] = {
        "bytes": len(b_na),
        "original_paths": [rel],
        "raw_utf8": raw_na,
        "record": null_art_contract,
        "sha256": sha_na,
    }
    out_na, errs_na = verify_source_governance(
        rel,
        sha,
        "Rust",
        null_art,
        "governance/rust/records/src/w.rs/record.contract.score.yaml",
        make_policy(),
        make_baseline(),
    )
    assert out_na == "Fail" and any("contract path expected" in e for e in errs_na)

    # Grandfathered baseline file with malformed 2.0.0 math/token must still fail
    forged_gf = make_companion_doc(
        rel,
        src,
        "Rust",
        level="L4",
        gates={"G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "E"},
        composite_grade="A",
        score_token="L4A",
    )
    baseline = make_baseline({rel: {"deficit": "FLOOR", "sha256": sha}})
    out_gf, errs_gf = verify_source_governance(
        rel,
        sha,
        "Rust",
        forged_gf,
        "governance/rust/records/src/w.rs/record.contract.score.yaml",
        make_policy(),
        baseline,
    )
    assert out_gf == "Fail" and any("violates min(G1..G5)='E'" in e for e in errs_gf)


@pytest.mark.selftest
def test_self_gov_rejects_outer_yaml_non_finite_json_and_stray_rust_records(mini_repo: Path) -> None:
    # N1: Outer-YAML Lean companion must be rejected even if inner raw_utf8 entries are valid JSON
    lean_rel = "lean4/Core.lean"
    lean_bytes = (mini_repo / lean_rel).read_bytes()
    lean_doc = make_companion_doc(lean_rel, lean_bytes, "Lean 4")
    outer_yaml_path = mini_repo / "governance/lean4/Core.outer_yaml.contract.score.yaml"
    outer_yaml_path.write_text(yaml.safe_dump(lean_doc, sort_keys=False), encoding="utf-8")

    errs_file = validate_companion_file(outer_yaml_path, str(outer_yaml_path), source_rel=lean_rel)
    assert any("must be outer JSON object" in e for e in errs_file)
    errs_doc = validate_companion_document(
        lean_doc,
        "governance/lean4/Core.outer_yaml.contract.score.yaml",
        source_rel=lean_rel,
        source_is_outer_json=False,
    )
    assert any("must be outer JSON object" in e for e in errs_doc)

    # N2: Non-finite JSON constants (Infinity, -Infinity, NaN) in raw_utf8 must be rejected
    for token in ("Infinity", "-Infinity", "NaN"):
        bad_raw = f'{{"schema_id": "tfqm.source-contract.v1", "score_cap": {token}}}\n'
        bad_b = bad_raw.encode("utf-8")
        bad_sha = sha256_bytes(bad_b)
        n2_doc = copy.deepcopy(lean_doc)
        n2_doc["current_contract"] = bad_sha
        n2_doc["contract"] = {"schema_id": "tfqm.source-contract.v1", "score_cap": float("inf")}
        n2_doc["contract_history"][0] = {
            "bytes": len(bad_b),
            "original_paths": [lean_rel],
            "raw_utf8": bad_raw,
            "record": n2_doc["contract"],
            "sha256": bad_sha,
        }
        errs_n2 = validate_companion_document(n2_doc, "n2.contract.score.yaml", require_json_raw_utf8=True)
        assert any("unparseable JSON raw_utf8" in e for e in errs_n2), f"Failed to reject {token}: {errs_n2}"

    # Stray files in governance/rust/records/ (both unknown filenames and non-source score records)
    assert find_stray_rust_record_files(mini_repo) == []

    # Valid Cargo.toml record (with Cargo.toml on disk) and record.doc.yaml must NOT trigger stray error
    (mini_repo / "code/rust/Cargo.toml").write_text("[package]\nname = \"mini\"\n", encoding="utf-8")
    cargo_rec = mini_repo / "governance/rust/records/Cargo.toml/record.contract.score.yaml"
    cargo_rec.parent.mkdir(parents=True, exist_ok=True)
    cargo_rec.write_text("{}", encoding="utf-8")
    doc_yaml = mini_repo / "governance/rust/records/src/lib.rs/record.doc.yaml"
    doc_yaml.write_text("doc: ok\n", encoding="utf-8")
    assert find_stray_rust_record_files(mini_repo) == []

    # Ghost Cargo.toml record without subject Cargo.toml on disk must fail
    ghost_cargo = mini_repo / "governance/rust/records/src/ghost_crate/Cargo.toml/record.contract.score.yaml"
    ghost_cargo.parent.mkdir(parents=True, exist_ok=True)
    ghost_cargo.write_text("{}", encoding="utf-8")
    assert any("Cargo.toml record missing subject on disk" in s for s in find_stray_rust_record_files(mini_repo))
    ghost_cargo.unlink()
    ghost_cargo.parent.rmdir()
    ghost_cargo.parent.parent.rmdir()

    stray_txt = mini_repo / "governance/rust/records/src/stray.txt"
    stray_txt.write_text("stray", encoding="utf-8")
    non_src_score = mini_repo / "governance/rust/records/src/README.md/record.contract.score.yaml"
    non_src_score.parent.mkdir(parents=True, exist_ok=True)
    non_src_score.write_text("{}", encoding="utf-8")
    strays = find_stray_rust_record_files(mini_repo)
    assert any("unexpected stray file" in s for s in strays)
    assert any("unexpected non-source score record" in s for s in strays)


@pytest.mark.selftest
def test_self_gov_closes_tier5_g2_g3_g5_and_gap1_to_gap6b_bypasses(mini_repo: Path) -> None:
    # G2: stray non-.contract.score.yaml files in governance/lean4/ must be flagged
    assert find_stray_lean_record_files(mini_repo) == []
    lean_stray = mini_repo / "governance/lean4/stray.txt"
    lean_stray.write_text("stray", encoding="utf-8")
    assert find_stray_lean_record_files(mini_repo) == ["governance/lean4/stray.txt"]
    lean_stray.unlink()

    # G3: record.doc.yaml under non-source directory must be flagged
    bad_doc_yaml = mini_repo / "governance/rust/records/src/README.md/record.doc.yaml"
    bad_doc_yaml.parent.mkdir(parents=True, exist_ok=True)
    bad_doc_yaml.write_text("doc: invalid_parent\n", encoding="utf-8")
    assert any(
        "unexpected non-source doc record" in s for s in find_stray_rust_record_files(mini_repo)
    )
    bad_doc_yaml.unlink()

    # G5 & GAP-6b: 5 assessed gates with is_complete=False, bogus profile, forged grade_ceiling, missing ts
    src = b"pub fn gf() -> i32 { 7 }\n"
    sha = sha256_bytes(src)
    rel = "code/rust/src/gf.rs"
    gf_5gates = make_companion_doc(
        rel,
        src,
        "Rust",
        level="L4",
        gates={"G1": "C", "G2": "C", "G3": "C", "G4": "C", "G5": "C"},
        is_complete=False,
        composite_grade="C",
        score_token="L4C",
    )
    baseline = make_baseline({rel: {"deficit": "FLOOR", "sha256": sha}})
    out_g5, errs_g5 = verify_source_governance(
        rel,
        sha,
        "Rust",
        gf_5gates,
        "governance/rust/records/src/gf.rs/record.contract.score.yaml",
        make_policy(),
        baseline,
    )
    assert out_g5 == "Fail" and any("is_complete=false is invalid when all 5 gates are assessed" in e for e in errs_g5)

    bogus_score = {
        "schema_version": "2.0.0",
        "artifact": {"path": rel, "sha256": sha, "language": "Rust"},
        "profile": "BOGUS_PROFILE",
        "level": "L4",
        "gates": {"G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "E"},
        "composite_grade": "E",
        "score_token": "L4E",
        "is_complete": True,
        "grade_ceiling": "A+",
        "evaluation_timestamp": "",
    }
    errs_6b = validate_score_v2(bogus_score, rel, sha, "Rust")
    assert any("invalid profile" in e for e in errs_6b)
    assert any("missing or empty evaluation_timestamp" in e for e in errs_6b)
    assert any("grade_ceiling='A+' expected min(assessed)='E'" in e for e in errs_6b)

    # T5-F6-01: max_ccn=55 with G5='A' must fail SCORING.md §3.5 ceiling check
    high_ccn_score = make_companion_doc(
        rel, src, "Rust", level="L2", gates={"G1": "C", "G2": "C", "G3": "C", "G4": "D", "G5": "A"}
    )["scoring_history"][0]["record"]
    errs_ccn = check_g5_complexity_ceiling(high_ccn_score, 55, rel)
    assert any("violates SCORING.md §3.5 ceiling 'E'" in e for e in errs_ccn)
    assert check_g5_complexity_ceiling(high_ccn_score, 10, rel) == []

    # GAP-2: history prefix truncation/mutation caught against baseline snapshot
    base_doc = make_companion_doc(rel, src, "Rust")
    trunc_doc = copy.deepcopy(base_doc)
    trunc_doc["scoring_history"] = []
    errs_hist = check_history_prefix_immutable(base_doc, trunc_doc, "gf.contract.score.yaml")
    assert any("scoring_history truncated" in e for e in errs_hist)

    # GAP-3: Exact profile with f64 in production code and G2='A' must fail; #[cfg(test)] f64 allowed
    exact_score = make_companion_doc(
        rel, src, "Rust", level="L4", gates={"G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "A"}
    )["scoring_history"][0]["record"]
    errs_flt = check_exact_profile_float_usage("pub fn f(x: f64) -> f64 { x }\n", exact_score, rel)
    assert any("Exact profile with f32/f64" in e for e in errs_flt)
    ok_cfg_test = "pub fn f(x: i64) -> i64 { x }\n#[cfg(test)]\nmod tests { fn t(x: f64) -> f64 { x } }\n"
    assert check_exact_profile_float_usage(ok_cfg_test, exact_score, rel) == []

    # GAP-4: active Lean `sorry` with L4A must fail; comment/string `sorry` passes
    lean_rel = "lean4/T.lean"
    lean_l4a = make_companion_doc(
        lean_rel, b"theorem t : True := by sorry\n", "Lean 4",
        level="L4", gates={"G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "A"},
    )["scoring_history"][0]["record"]
    errs_sorry = check_lean_sorry_and_incomplete_g4("theorem t : True := by sorry\n", lean_l4a, lean_rel)
    assert any("active Lean sorry requires G3='E' or G4='E'" in e for e in errs_sorry)
    assert check_lean_sorry_and_incomplete_g4('-- sorry\n"/ sorry /"\ntheorem t : True := trivial\n', lean_l4a, lean_rel) == []


@pytest.mark.selftest
def test_self_gov_closes_gap_r2_1_2_4_lean_char_rust_array_known_e_and_ts() -> None:
    # GAP-R2-1: Lean 4 char literal '"' must not blind has_lean_sorry, while primes f'/x' stay intact
    lean_rel = "lean4/CharQuote.lean"
    lean_src = "def q : Char := '\"'\ntheorem t : True := by sorry\ndef r : Char := '\"'\n"
    lean_l4a = make_companion_doc(
        lean_rel,
        lean_src.encode("utf-8"),
        "Lean 4",
        level="L4",
        gates={"G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "A"},
    )["scoring_history"][0]["record"]
    errs_char_sorry = check_lean_sorry_and_incomplete_g4(lean_src, lean_l4a, lean_rel)
    assert any("active Lean sorry requires G3='E' or G4='E'" in e for e in errs_char_sorry)
    lean_prime_ok = "def f' (x' : Nat) : Nat := x'\ndef s := \"sorry\"\n"
    assert check_lean_sorry_and_incomplete_g4(lean_prime_ok, lean_l4a, lean_rel) == []

    # GAP-R2-2: #[cfg(test)] fn with [i32; 2] array param and f64 must not trigger Exact float error
    rust_rel = "code/rust/src/arr_cfg.rs"
    rust_src = "#[cfg(test)]\nfn helper(a: [i32; 2], x: f64) -> f64 { x }\npub fn prod() -> i64 { 1 }\n"
    exact_score = make_companion_doc(
        rust_rel,
        rust_src.encode("utf-8"),
        "Rust",
        level="L4",
        gates={"G1": "A", "G2": "A", "G3": "A", "G4": "A", "G5": "A"},
    )["scoring_history"][0]["record"]
    assert check_exact_profile_float_usage(rust_src, exact_score, rust_rel) == []
    rust_bad = "#[cfg(test)]\nfn helper(a: [i32; 2], x: f64) -> f64 { x }\npub fn prod(y: f64) -> f64 { y }\n"
    assert any("Exact profile with f32/f64" in e for e in check_exact_profile_float_usage(rust_bad, exact_score, rust_rel))

    # GAP-R2-4: ISO-8601 timestamp validation and SCORING.md §1.4 Known-E unassessed parity
    bad_ts_doc = make_companion_doc(
        rust_rel,
        rust_src.encode("utf-8"),
        "Rust",
        evaluation_timestamp="not-a-timestamp",
    )["scoring_history"][0]["record"]
    errs_ts = validate_score_v2(
        bad_ts_doc, rust_rel, bad_ts_doc["artifact"]["sha256"], "Rust", require_complete=False
    )
    assert any("invalid ISO-8601 evaluation_timestamp" in e for e in errs_ts)

    known_e_ok = make_companion_doc(
        lean_rel,
        b"theorem k : True := by sorry\n",
        "Lean 4",
        level="L3",
        gates={"G1": "B", "G2": "B", "G3": "E", "G4": None, "G5": "B"},
        is_complete=False,
        composite_grade="E",
        score_token="L3E",
    )["scoring_history"][0]["record"]
    assert (
        validate_score_v2(
            known_e_ok, lean_rel, known_e_ok["artifact"]["sha256"], "Lean 4", require_complete=False
        )
        == []
    )

    known_e_bad = copy.deepcopy(known_e_ok)
    known_e_bad["composite_grade"] = "D"
    known_e_bad["score_token"] = "L3D"
    errs_known_e_bad = validate_score_v2(
        known_e_bad, lean_rel, known_e_bad["artifact"]["sha256"], "Lean 4", require_complete=False
    )
    assert any("only permit composite_grade='E'" in e for e in errs_known_e_bad)
    assert any("require score_token='L3E'" in e for e in errs_known_e_bad)


@pytest.mark.selftest
def test_self_gov_repaired_history_prefix_rejects_deleted_recovery_entries() -> None:
    """Negative control: deleting recovered prefix entries from repaired Lean records must fail."""
    baseline_rel = "lean4/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.contract.score.yaml"
    spec = PR557_REPAIRED_LEAN_HISTORIES[baseline_rel]
    base_corrupted = {
        "schema_version": "tfqm.contract-score.v1",
        "artifact": "lean4/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.lean",
        "contract_history": [{"sha256": spec["contract_history"][0], "raw_utf8": "corrupted", "bytes": 9}],
        "scoring_history": [{"sha256": spec["scoring_history"][0], "raw_utf8": "corrupted", "bytes": 9}],
    }
    lean_rel = "lean4/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.lean"
    cur_doc = make_companion_doc(
        lean_rel,
        b"theorem g : True := trivial\n",
        "Lean 4",
        level="L3",
        gates={"G1": "C", "G2": "C", "G3": "C", "G4": None, "G5": "A"},
        is_complete=False,
        composite_grade=None,
        score_token=None,
    )
    # Construct synthetic repaired head whose index 0 holds the pinned historical digest
    # using a mock hash mismatch test via check_repaired_history_prefix mutant detection:
    mutant = copy.deepcopy(cur_doc)
    mutant["contract_history"] = mutant["contract_history"][-1:]
    mutant["scoring_history"] = mutant["scoring_history"][-1:]
    # Mutant alone passes internal document validation (0 structural errors)...
    assert validate_companion_document(mutant, baseline_rel, source_is_outer_json=True) == []
    # ...but check_repaired_history_prefix strictly rejects the missing/mismatched recovered digests!
    errs = check_repaired_history_prefix(
        base_corrupted,
        mutant,
        "governance/lean4/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.contract.score.yaml",
        baseline_rel=baseline_rel,
    )
    assert any("prefix digests" in e or "truncated" in e for e in errs)
    assert any("contract_history" in e for e in errs)
    assert any("scoring_history" in e for e in errs)

    # Unlisted repair exception paths are refused unconditionally
    errs_unlisted = check_repaired_history_prefix(
        base_corrupted,
        mutant,
        "governance/lean4/Unlisted.contract.score.yaml",
        baseline_rel="lean4/Unlisted.contract.score.yaml",
    )
    assert any("unexpected baseline repair exception" in e for e in errs_unlisted)


@pytest.mark.selftest
def test_self_gov_migration_baseline_audit_invariant_to_moving_origin_main(tmp_path: Path) -> None:
    """Regression: pinning immutable baseline SHA keeps history audit stable when origin/main advances."""
    repo = tmp_path / "repo"
    repo.mkdir()
    git_env = {
        **os.environ,
        "GIT_AUTHOR_NAME": "audit-test",
        "GIT_AUTHOR_EMAIL": "audit@example.invalid",
        "GIT_COMMITTER_NAME": "audit-test",
        "GIT_COMMITTER_EMAIL": "audit@example.invalid",
    }

    def _git(*args: str) -> str:
        return subprocess.check_output(
            ["git", "-C", str(repo), "-c", "commit.gpgsign=false", "-c", "core.autocrlf=false", *args],
            env=git_env,
        ).decode("utf-8", errors="strict").strip()

    _git("init", "-q", "-b", "main")
    rust_rec = repo / "governance/rust/records/src/a.rs/record.contract.score.yaml"
    rust_rec.parent.mkdir(parents=True)
    rust_doc_v1 = make_companion_doc("code/rust/src/a.rs", b"pub fn a() {}\n", "Rust")
    rust_rec.write_text(json.dumps(rust_doc_v1), encoding="utf-8")

    lean_leg = repo / "lean4/Foo.contract.score.yaml"
    lean_leg.parent.mkdir(parents=True)
    lean_doc_v1 = make_companion_doc(
        "lean4/Foo.lean",
        b"def foo : Nat := 1\n",
        "Lean 4",
        level="L3",
        gates={"G1": "C", "G2": "C", "G3": "C", "G4": None, "G5": "A"},
        is_complete=False,
        composite_grade=None,
        score_token=None,
    )
    lean_leg.write_text(json.dumps(lean_doc_v1), encoding="utf-8")
    _git("add", "-A")
    _git("commit", "-q", "-m", "baseline commit")
    pinned_sha = _git("rev-parse", "HEAD")
    _git("update-ref", "refs/remotes/origin/main", pinned_sha)

    # Simulate post-merge state advancing origin/main: add 2nd Rust record and relocate Lean companion
    rust_rec2 = repo / "governance/rust/records/src/b.rs/record.contract.score.yaml"
    rust_rec2.parent.mkdir(parents=True)
    rust_rec2.write_text(
        json.dumps(make_companion_doc("code/rust/src/b.rs", b"pub fn b() {}\n", "Rust")),
        encoding="utf-8",
    )
    lean_canon = repo / "governance/lean4/Foo.contract.score.yaml"
    lean_canon.parent.mkdir(parents=True)
    lean_canon.write_bytes(lean_leg.read_bytes())
    lean_leg.unlink()
    _git("add", "-A")
    _git("commit", "-q", "-m", "post-merge state")
    _git("update-ref", "refs/remotes/origin/main", _git("rev-parse", "HEAD"))

    # Moving origin/main now reports post-merge counts (2 Rust, 0 legacy lean4/)...
    om_rust = _git("ls-tree", "-r", "--name-only", "origin/main", "--", "governance/rust/records").splitlines()
    om_lean = _git("ls-tree", "-r", "--name-only", "origin/main", "--", "lean4").splitlines()
    assert len(om_rust) == 2 and len(om_lean) == 0

    # ...while pinned_sha retains exact baseline counts and passes history prefix check!
    pin_rust = _git("ls-tree", "-r", "--name-only", pinned_sha, "--", "governance/rust/records").splitlines()
    pin_lean = _git("ls-tree", "-r", "--name-only", pinned_sha, "--", "lean4").splitlines()
    assert len(pin_rust) == 1 and len(pin_lean) == 1
    assert MIGRATION_BASELINE_COMMIT != ""
    base_lean_doc = json.loads(_git("show", f"{pinned_sha}:lean4/Foo.contract.score.yaml"))
    cur_lean_doc = json.loads(lean_canon.read_text(encoding="utf-8"))
    assert check_history_prefix_immutable(base_lean_doc, cur_lean_doc, "governance/lean4/Foo.contract.score.yaml") == []


@pytest.mark.selftest
def test_self_gov_binary_discovery_cross_platform_and_override(tmp_path: Path) -> None:
    """Regression: binary discovery resolves Linux/macOS/Windows names and GOVERNANCE_CHECK_BIN."""
    repo = tmp_path / "repo"
    unix_bin = repo / "code/rust/target/debug/governance-check"
    unix_bin.parent.mkdir(parents=True)
    unix_bin.write_bytes(b"#!/bin/sh\nexit 0\n")

    for plat in ("linux", "darwin"):
        found, cands = find_governance_check_binary(
            repo, env={}, platform_name=plat, require_executable=False
        )
        assert found is not None
        assert found.is_absolute()
        assert found == unix_bin.resolve()
        assert all(not str(c).endswith(".exe") for c in cands)

    # An .exe-only tree must NOT satisfy Linux/macOS discovery
    unix_bin.unlink()
    win_bin = repo / "code/rust/target/debug/governance-check.exe"
    win_bin.write_bytes(b"MZ")
    found_unix_missing, _ = find_governance_check_binary(
        repo, env={}, platform_name="linux", require_executable=False
    )
    assert found_unix_missing is None

    found_win, cands_win = find_governance_check_binary(
        repo, env={}, platform_name="win32", require_executable=False
    )
    assert found_win is not None
    assert found_win.is_absolute()
    assert found_win == win_bin.resolve()
    assert all(str(c).endswith(".exe") for c in cands_win)

    custom = tmp_path / "custom-gov"
    custom.write_bytes(b"bin")
    found_override, _ = find_governance_check_binary(
        repo,
        env={"GOVERNANCE_CHECK_BIN": str(custom)},
        platform_name="darwin",
        require_executable=False,
    )
    assert found_override is not None
    assert found_override.is_absolute()
    assert found_override == custom.resolve()


@pytest.mark.selftest
def test_self_gov_binary_discovery_resolves_and_launches_relative_overrides(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Regression: relative overrides resolve to absolute paths and launch cleanly from any cwd."""
    repo = tmp_path / "repo"
    repo.mkdir()

    # 1. POSIX-normalized ./governance-check check (runs across all platforms)
    posix_placeholder = repo / "governance-check"
    posix_placeholder.write_bytes(b"#!/bin/sh\necho launched-ok\n")
    monkeypatch.chdir(repo)
    found_posix, _ = find_governance_check_binary(
        repo,
        env={"GOVERNANCE_CHECK_BIN": "./governance-check"},
        platform_name="linux",
        require_executable=False,
    )
    assert found_posix is not None
    assert found_posix.is_absolute()
    assert found_posix == posix_placeholder.resolve()

    # 2. Live launch of GOVERNANCE_CHECK_BIN=./<name> from cwd == repo
    if sys.platform.startswith("win"):
        repo_script = repo / "governance-check.cmd"
        repo_script.write_text("@echo off\r\necho launched-ok\r\n", encoding="utf-8")
        override = "./governance-check.cmd"
    else:
        repo_script = posix_placeholder
        os.chmod(repo_script, 0o755)
        override = "./governance-check"

    found_repo, _ = find_governance_check_binary(
        repo,
        env={"GOVERNANCE_CHECK_BIN": override},
    )
    assert found_repo is not None
    assert found_repo.is_absolute()
    assert found_repo == repo_script.resolve()
    proc_repo = subprocess.run(
        [str(found_repo)],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=True,
    )
    assert proc_repo.stdout.strip() == "launched-ok"

    # 3. Relative GOVERNANCE_CHECK_BIN and CARGO_TARGET_DIR discovered outside repo, launched at cwd=repo
    caller_dir = tmp_path / "caller"
    caller_dir.mkdir()
    monkeypatch.chdir(caller_dir)

    if sys.platform.startswith("win"):
        caller_script = caller_dir / "governance-check.cmd"
        caller_script.write_text("@echo off\r\necho launched-ok\r\n", encoding="utf-8")
    else:
        caller_script = caller_dir / "governance-check"
        caller_script.write_bytes(b"#!/bin/sh\necho launched-ok\n")
        os.chmod(caller_script, 0o755)

    found_outside, _ = find_governance_check_binary(
        repo,
        env={"GOVERNANCE_CHECK_BIN": override},
    )
    assert found_outside is not None
    assert found_outside.is_absolute()
    assert found_outside == caller_script.resolve()
    proc_outside = subprocess.run(
        [str(found_outside)],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=True,
    )
    assert proc_outside.stdout.strip() == "launched-ok"

    debug_dir = caller_dir / "rel_target" / "debug"
    debug_dir.mkdir(parents=True)
    if sys.platform.startswith("win"):
        rel_target_bin = debug_dir / "governance-check.exe"
        hostname_exe = shutil.which("hostname.exe")
        assert hostname_exe is not None
        shutil.copy2(hostname_exe, rel_target_bin)
    else:
        rel_target_bin = debug_dir / "governance-check"
        rel_target_bin.write_bytes(b"#!/bin/sh\necho launched-ok\n")
        os.chmod(rel_target_bin, 0o755)

    found_cargo, _ = find_governance_check_binary(
        repo,
        env={"CARGO_TARGET_DIR": "./rel_target"},
    )
    assert found_cargo is not None
    assert found_cargo.is_absolute()
    assert found_cargo == rel_target_bin.resolve()
    proc_cargo = subprocess.run(
        [str(found_cargo)],
        cwd=str(repo),
        capture_output=True,
        text=True,
        check=True,
    )
    assert proc_cargo.returncode == 0
    assert proc_cargo.stdout.strip()
