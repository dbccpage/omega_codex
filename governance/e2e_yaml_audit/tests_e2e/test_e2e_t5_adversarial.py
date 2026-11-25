"""Tier 5 E2E adversarial hardening and cross-deliverable parity tests."""

from __future__ import annotations

import json
import re
import subprocess
from collections import Counter
from pathlib import Path
from typing import Any

import pytest
from audit_lib.claim_hygiene import find_forbidden_phrases
from audit_lib.governance_validators import (
    MIGRATION_BASELINE_COMMIT,
    MIGRATION_PRE_PR557_COMMIT,
    PR557_REPAIRED_LEAN_HISTORIES,
    _current_history_entry,
    check_exact_profile_float_usage,
    check_g5_complexity_ceiling,
    check_history_prefix_immutable,
    check_lean_sorry_and_incomplete_g4,
    check_repaired_history_prefix,
    find_governance_check_binary,
    find_residual_cache_dirs,
    find_stray_lean_record_files,
    find_stray_rust_record_files,
    validate_companion_document,
    validate_score_v2,
    verify_source_governance,
)
from audit_lib.inventory_validators import (
    CODE_EXTENSIONS,
    TEST_TIER_KEYS,
    validate_inventory_complexity,
)
from audit_lib.repo_discovery import (
    count_python_test_defs,
    count_rust_test_attrs,
    mask_rust_cfg_test_blocks,
    strip_rust_comments_and_strings,
)
from audit_lib.yaml_fastload import load_strict_json_object_file, sha256_file
from tests_e2e.conftest import expected_lean_record_rel, require_deliverable

_RUST_FLOAT_RE = re.compile(r"\b(?:f32|f64)\b")
_GOVERNANCE_SUMMARY_RE = re.compile(
    r"^checked (\d+): (\d+) pass, (\d+) grandfathered, (\d+) boilerplate, (\d+) failed$"
)


def _require_git_commit(repo_root: Path, commit: str) -> None:
    """Ensure immutable `commit` exists locally (fail with shallow-fetch instructions if absent)."""
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "cat-file", "-e", f"{commit}^{{commit}}"],
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Pinned migration baseline commit {commit} is missing in this clone; "
            f"for shallow checkouts run: git fetch origin {MIGRATION_BASELINE_COMMIT} {MIGRATION_PRE_PR557_COMMIT}"
        )


def _git_ref_paths(repo_root: Path, pathspec: str, *, ref: str) -> set[str]:
    """Return POSIX paths tracked at an explicit immutable Git `ref` under `pathspec`."""
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "ls-tree", "-r", "--name-only", "-z", ref, "--", pathspec],
        capture_output=True,
        check=True,
    )
    raw = proc.stdout.decode("utf-8", errors="strict")
    return {p for p in raw.split("\0") if p}


def _git_cat_file_batch_ref(repo_root: Path, ref: str, paths: list[str]) -> dict[str, bytes]:
    """Read `<ref>:<path>` blobs from Git in a single `git cat-file --batch` call."""
    if not paths:
        return {}
    specs = "\n".join(f"{ref}:{p}" for p in paths) + "\n"
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "cat-file", "--batch"],
        input=specs.encode("utf-8"),
        capture_output=True,
        check=True,
    )
    raw = proc.stdout
    pos = 0
    out: dict[str, bytes] = {}
    for p in paths:
        nl = raw.index(b"\n", pos)
        header = raw[pos:nl].decode("utf-8", errors="strict")
        pos = nl + 1
        parts = header.split(" ")
        if len(parts) < 3 or parts[1] != "blob":
            raise AssertionError(f"Unexpected git cat-file header for {ref}:{p}: {header!r}")
        size = int(parts[2])
        blob = raw[pos : pos + size]
        pos += size + 1  # skip trailing '\n'
        out[p] = blob
    return out


@pytest.mark.tier5
def test_t5_f2_strict_boilerplate_and_echo_check(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    by_summary: dict[str, list[str]] = {}
    echo_hits: list[str] = []
    hygiene_hits: list[str] = []

    for rel, entry in code_inventory_index.items():
        summary = str(entry.get("role_summary", "")).strip()
        by_summary.setdefault(summary, []).append(rel)
        stripped = summary.rstrip(".,;:!?").strip()
        stem = Path(entry["filename"]).stem
        if stripped in (entry["filename"], rel, stem):
            echo_hits.append(f"{rel}: {summary!r}")
        hits = find_forbidden_phrases(summary)
        if hits:
            hygiene_hits.append(f"{rel}: {hits}")

    worst_text, worst_paths = max(by_summary.items(), key=lambda kv: len(kv[1]))
    assert len(worst_paths) <= 5, (
        f"Boilerplate group size {len(worst_paths)} > 5 for {worst_text!r}: {worst_paths[:5]}"
    )
    assert echo_hits == [], f"Punctuation-normalized filename echo summaries: {echo_hits[:10]}"
    assert hygiene_hits == [], f"NFKD/diacritic claim-hygiene violations: {hygiene_hits[:10]}"


@pytest.mark.tier5
def test_t5_f3_all_py_and_rust_test_files_and_hdl_mutants(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    doc = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")

    # 1. All 8 .py files checked unconditionally (no /tests/ path filter)
    py_entries = [
        (rel, entry)
        for rel, entry in sorted(code_inventory_index.items())
        if entry.get("extension") == ".py"
    ]
    assert len(py_entries) == 8
    py_mismatches: list[str] = []
    for rel, entry in py_entries:
        live_py = count_python_test_defs((repo_root / "code" / rel).read_text(encoding="utf-8"))
        recorded_total = sum(entry["tests"].values())
        if recorded_total < live_py:
            py_mismatches.append(f"{rel}: live_py={live_py} > recorded={recorded_total}")
    assert py_mismatches == [], f"Python test undercounts: {py_mismatches}"

    # 2. Non-inflation upper bound on rust/tests/ files (excluding declared m1_caveat_1 targets)
    methodology = doc["test_counting_methodology"]
    caveat_targets = set(methodology["m1_caveat_1_is_test_file_targets"]["targets"].keys())
    expected_caveat_targets = {
        "rust/tests/e2e_campaign/campaign_model.py",
        "rust/tests/fixture_register.rs",
        "rust/tests/tfqm_finite_hilbert/lib.rs",
    }
    assert caveat_targets == expected_caveat_targets, f"Unexpected caveat_targets drift: {caveat_targets}"
    inflated: list[str] = []
    for rel, entry in sorted(code_inventory_index.items()):
        if entry.get("extension") != ".rs" or not rel.startswith("rust/tests/"):
            continue
        if rel in caveat_targets:
            continue
        live_attrs = count_rust_test_attrs((repo_root / "code" / rel).read_text(encoding="utf-8"))[
            "active_test_attrs"
        ]
        recorded_total = sum(entry["tests"].values())
        if recorded_total != live_attrs:
            inflated.append(f"{rel}: live_active_attrs={live_attrs}, recorded={recorded_total}")
    assert inflated == [], f"rust/tests/ non-inflation mismatches: {inflated[:10]}"

    # 3. per_file_test_counts_sum parity across all 4 tiers
    tier_sums = {
        tier: sum(entry["tests"][tier] for entry in code_inventory_index.values())
        for tier in TEST_TIER_KEYS
    }
    declared_sums = methodology["per_file_test_counts_sum"]
    for tier in TEST_TIER_KEYS:
        assert tier_sums[tier] == declared_sums[tier], (
            f"per_file_test_counts_sum[{tier}] mismatch: computed={tier_sums[tier]} != declared={declared_sums[tier]}"
        )
    assert sum(tier_sums.values()) == declared_sums["total"]

    # 4. HDL mutants.sh attribution check
    mut_sh_rel = "rust/src/atpu/omega_atpu/hdl/tb/mutants.sh"
    mut_sh_text = (repo_root / "code" / mut_sh_rel).read_text(encoding="utf-8")
    assert "atpu_rank_check.v" in mut_sh_text and "atpu_uart_top.v" in mut_sh_text
    assert sum(code_inventory_index[mut_sh_rel]["tests"].values()) == 0
    assert code_inventory_index["rust/src/atpu/omega_atpu/hdl/rtl/atpu_rank_check.v"]["tests"]["mutation"] == 8
    assert code_inventory_index["rust/src/atpu/omega_atpu/hdl/rtl/atpu_uart_top.v"]["tests"]["mutation"] == 5
    assert methodology["own_test_counts"]["hdl_mutants_from_mutants_sh"] == 13


@pytest.mark.tier5
def test_t5_f4_strict_method_sum_prod_and_line_bounds(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
) -> None:
    doc = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    errs = validate_inventory_complexity(doc, strict_method_sum=True)
    assert errs == [], f"strict_method_sum complexity errors ({len(errs)}): {errs[:10]}"

    bad_line_bounds: list[str] = []
    for rel, entry in code_inventory_index.items():
        if entry.get("extension") not in CODE_EXTENSIONS:
            continue
        nlines = len((repo_root / "code" / rel).read_bytes().splitlines())
        for m in entry["complexity"]["methods"]:
            if m["end_line"] > nlines:
                bad_line_bounds.append(f"{rel}:{m['name']} end_line={m['end_line']} > {nlines}")
    assert bad_line_bounds == [], f"Method end_line exceeds file line count: {bad_line_bounds[:10]}"


@pytest.mark.tier5
def test_t5_f5_sha256_and_dag_bindings_parity(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    dag_audit_manifest_loaded: tuple[dict[str, Any] | None, str | None],
    dag_master_extract_loaded: tuple[dict[str, Any] | None, str | None],
) -> None:
    inv = require_deliverable(code_inventory_loaded, "code_inventory.yaml", repo_root / "code_inventory.yaml")
    manifest = require_deliverable(
        dag_audit_manifest_loaded, "dag_audit_manifest.yaml", repo_root / "dag_audit_manifest.yaml"
    )
    extract = require_deliverable(
        dag_master_extract_loaded, "dag_master_extract.yaml", repo_root / "dag_master_extract.yaml"
    )

    # 1. All 40/40 dag_files SHA-256, size_bytes, and classification_counts
    dag_files = manifest["dag_files"]
    assert len(dag_files) == 40
    class_counts: Counter[str] = Counter()
    for item in dag_files:
        p = repo_root / item["path"]
        assert p.is_file(), f"Missing DAG file {item['path']}"
        assert item["sha256"] == sha256_file(p), f"{item['path']}: sha256 mismatch"
        assert item["size_bytes"] == p.stat().st_size, f"{item['path']}: size_bytes mismatch"
        class_counts[item["classification"]] += 1
    assert dict(class_counts) == manifest["summary"]["classification_counts"]
    assert manifest["lean4_doc_yaml_audit"]["total_files"] == 123
    assert len(manifest["lean4_doc_yaml_audit"]["orphaned_without_lean_source"]) == 7

    # 2. All 6/6 sources SHA-256 in dag_master_extract.yaml
    sources = extract["sources"]
    assert len(sources) == 6
    for src in sources:
        p = repo_root / src["path"]
        assert p.is_file(), f"Missing extract source {src['path']}"
        assert src["sha256"] == sha256_file(p), f"{src['path']}: extract sha256 mismatch"

    # 3. code_inventory.yaml dag_useful_data SHA-256 bindings and embedded summary parity
    useful = inv["dag_useful_data"]
    assert useful["dag_master_extract_sha256"] == sha256_file(repo_root / "dag_master_extract.yaml")
    assert useful["dag_audit_manifest_sha256"] == sha256_file(repo_root / "dag_audit_manifest.yaml")
    assert useful["sources"] == sources

    ext_dag_sum = extract["derivation_dag_summary"]
    u_dag_sum = useful["derivation_dag_summary"]
    expected_u_dag_sum = {
        **{k: v for k, v in ext_dag_sum.items() if k != "source_graphs"},
        "source_graph_keys": sorted(ext_dag_sum["source_graphs"].keys()),
    }
    assert u_dag_sum == expected_u_dag_sum

    ext_wdp_sum = extract["wdp_adversarial_critiques_summary"]
    u_wdp_sum = useful["wdp_adversarial_critiques_summary"]
    expected_u_wdp_sum = {
        k: v
        for k, v in ext_wdp_sum.items()
        if k not in ("distinct_rust_checks", "distinct_rust_modules", "reviewed_node_ids")
    }
    assert u_wdp_sum == expected_u_wdp_sum

    assert useful["derivation_layout_summary"] == extract["derivation_layout_summary"]
    assert useful["tripartite_audit_and_test_gap_summary"] == extract["tripartite_audit_and_test_gap_summary"]
    assert useful["code_rust_dag_bindings_summary"] == {
        k: extract["code_rust_dag_bindings"][k]
        for k in (
            "missing_on_disk",
            "scope_note",
            "total_distinct_code_paths",
            "unstructured_prose_paths_excluded_count",
        )
    }
    assert useful["codex_spine_summary"] == {
        k: extract["codex_spine"][k]
        for k in ("assigned_nodes_count", "bands", "rungs", "schema", "unsorted_nodes_count")
    }
    assert useful["lean_inventory_summary"] == {
        "module_count": len(extract["lean_inventory"]),
        "theorems_checked": sum(int(m["theorems_checked"]) for m in extract["lean_inventory"]),
    }
    assert useful["terms_catalog_count"] == len(extract["terms_catalog"])
    assert useful["dag_audit_manifest_summary"] == manifest["summary"]

    # 4. 1,222/1,222 dag_bindings parity between code_inventory.yaml and dag_master_extract.yaml
    inv_bindings = {
        rel: entry["dag_bindings"]
        for rel, entry in code_inventory_index.items()
        if "dag_bindings" in entry
    }
    ext_raw = extract["code_rust_dag_bindings"]["by_rust_path"]
    ext_bindings = {
        (k.removeprefix("code/")): v
        for k, v in ext_raw.items()
    }
    assert len(inv_bindings) == 1224
    assert inv_bindings == ext_bindings


@pytest.mark.tier5
def test_t5_f6_01_g5_complexity_ceiling_and_file_max_ccn_consistency(
    repo_root: Path,
    code_inventory_loaded: tuple[dict[str, Any] | None, str | None],
    code_inventory_index: dict[str, dict[str, Any]],
    rust_py_sources: dict[str, str],
    rust_records_loaded: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    assert code_inventory_loaded[0] is not None
    by_source = rust_records_loaded["by_source"]
    baseline_entries = gov_baseline.get("entries", {})
    _require_git_commit(repo_root, MIGRATION_BASELINE_COMMIT)
    head_rust_records = _git_ref_paths(
        repo_root, "governance/rust/records", ref=MIGRATION_BASELINE_COMMIT
    )
    untouched_head_exceptions = {"rust/src/gleason_checks/src/ks_no_colouring.rs"}
    violations: list[str] = []
    ccn_mismatches: list[str] = []
    g5_none_violations: list[str] = []

    for rel, entry in sorted(code_inventory_index.items()):
        if entry.get("extension") not in CODE_EXTENSIONS:
            continue
        src = f"code/{rel}"
        rec_rel, doc = by_source[src]
        cur_entry = _current_history_entry(doc, "scoring_history", "current_scoring")
        assert cur_entry is not None
        score_obj = cur_entry["record"]
        comp = entry["complexity"]
        is_test_path = (
            "/tests/" in f"/{rel}" or rel.endswith("_test.rs") or rel.startswith("rust/tests/")
        )
        eff_ccn = comp["max_ccn"] if is_test_path else comp.get("prod_max_ccn", comp["max_ccn"])

        if rel in untouched_head_exceptions:
            assert score_obj.get("evaluation_timestamp", "").startswith("2026-11-17"), (
                f"Expected untouched HEAD timestamp for exception {rel}"
            )
            continue

        violations.extend(check_g5_complexity_ceiling(score_obj, eff_ccn, src))

        ts = str(score_obj.get("evaluation_timestamp", ""))
        is_m3_record = (rec_rel not in head_rust_records) or ts.startswith("2026-11-24")
        if is_test_path and is_m3_record:
            rec_ccn = (score_obj.get("metrics") or {}).get("file_max_ccn")
            if rec_ccn != eff_ccn:
                ccn_mismatches.append(f"{src}: metrics.file_max_ccn={rec_ccn!r} != eff_ccn={eff_ccn}")

        base_rec = baseline_entries.get(src)
        is_grandfathered = isinstance(base_rec, dict) and base_rec.get("sha256") == rust_py_sources.get(src)
        is_untouched_finite_prob = (
            rel.startswith("rust/src/finite_probability/")
            and rec_rel in head_rust_records
            and not ts.startswith("2026-11-24")
        )
        if (
            not is_grandfathered
            and not is_untouched_finite_prob
            and (score_obj.get("gates") or {}).get("G5") is None
        ):
            g5_none_violations.append(src)

    assert violations == [], f"G5 complexity ceiling violations ({len(violations)}): {violations[:10]}"
    assert ccn_mismatches == [], f"Non-HEAD/M3 test file_max_ccn mismatches ({len(ccn_mismatches)}): {ccn_mismatches[:10]}"
    assert g5_none_violations == [], f"Non-grandfathered G5=None violations ({len(g5_none_violations)}): {g5_none_violations[:10]}"

    # Explicitly pin the two >=51 CCN test files remediated from G5='A' -> G5='E'
    for pinned_src, expected_ccn in (
        ("code/rust/src/checks/checks_g09/tests/test_lggr_carrier_recovery.rs", 55),
        ("code/rust/tests/fqcd_strong_coupling_area_law_test.rs", 52),
    ):
        _, pinned_doc = by_source[pinned_src]
        pinned_cur = _current_history_entry(pinned_doc, "scoring_history", "current_scoring")
        assert pinned_cur is not None
        pinned_rec = pinned_cur["record"]
        assert pinned_rec["gates"]["G5"] == "E"
        assert pinned_rec["composite_grade"] == "E"
        assert pinned_rec["metrics"]["file_max_ccn"] == expected_ccn


@pytest.mark.tier5
def test_t5_f6_f7_02_exhaustive_git_index_history_prefix_immutability(
    repo_root: Path,
    rust_records_loaded: dict[str, Any],
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    """Verify append-only history against pinned immutable baseline commits (not moving origin/main).

    Shallow checkouts must fetch `MIGRATION_BASELINE_COMMIT` and `MIGRATION_PRE_PR557_COMMIT`.
    """
    _require_git_commit(repo_root, MIGRATION_BASELINE_COMMIT)
    _require_git_commit(repo_root, MIGRATION_PRE_PR557_COMMIT)

    rust_idx_paths = sorted(
        p
        for p in _git_ref_paths(repo_root, "governance/rust/records", ref=MIGRATION_BASELINE_COMMIT)
        if p.endswith("record.contract.score.yaml")
    )
    lean_idx_paths = sorted(
        p
        for p in _git_ref_paths(repo_root, "lean4", ref=MIGRATION_BASELINE_COMMIT)
        if p.endswith(".contract.score.yaml")
    )
    assert len(rust_idx_paths) == 400
    assert len(lean_idx_paths) == 1172

    blobs = _git_cat_file_batch_ref(repo_root, MIGRATION_BASELINE_COMMIT, rust_idx_paths + lean_idx_paths)
    pre557_paths = sorted(
        {spec["pre_pr557_path"] for spec in PR557_REPAIRED_LEAN_HISTORIES.values()}
    )
    pre557_blobs = _git_cat_file_batch_ref(repo_root, MIGRATION_PRE_PR557_COMMIT, pre557_paths)

    rust_errors: list[str] = []
    by_source = rust_records_loaded["by_source"]
    for idx_rel in rust_idx_paths:
        base_doc = json.loads(blobs[idx_rel])
        art = base_doc.get("artifact")
        if isinstance(art, str) and art in by_source:
            cur_rel, cur_doc = by_source[art]
        else:
            disk_path = repo_root / idx_rel
            assert disk_path.is_file(), f"Missing Rust record for baseline:{idx_rel}"
            cur_rel = idx_rel
            cur_doc = load_strict_json_object_file(disk_path, reject_bom=False)
        rust_errors.extend(check_history_prefix_immutable(base_doc, cur_doc, cur_rel))
    assert rust_errors == [], f"Rust baseline history prefix mutations ({len(rust_errors)}): {rust_errors[:10]}"

    sibling_set = set(lean_corpus["git_lean_all"])
    lean_by_norm = {re.sub(r"[^a-z0-9/]", "", s.lower()): s for s in sibling_set if s.endswith(".lean")}
    by_rel = lean_records_loaded["by_rel"]
    retired_by_rel = lean_records_loaded["retired_by_rel"]
    retired_by_name = {Path(k).name: (k, v) for k, v in retired_by_rel.items()}
    lean_errors: list[str] = []
    repaired_pr557_blobs: list[str] = []
    for idx_rel in lean_idx_paths:
        base_doc = json.loads(blobs[idx_rel])
        stem = idx_rel[: -len(".contract.score.yaml")]
        cand = stem if stem.endswith(".lean") else f"{stem}.lean"
        if cand in sibling_set:
            canon_rel = expected_lean_record_rel(cand, sibling_set)
            assert canon_rel in by_rel, f"Missing canonical Lean record {canon_rel} for baseline:{idx_rel}"
            cur_rel, cur_doc = canon_rel, by_rel[canon_rel]
        elif Path(idx_rel).name in retired_by_name:
            cur_rel, cur_doc = retired_by_name[Path(idx_rel).name]
        else:
            art = base_doc.get("artifact")
            assert isinstance(art, str), f"No artifact path for baseline:{idx_rel}"
            mapped = art if art in sibling_set else lean_by_norm.get(re.sub(r"[^a-z0-9/]", "", art.lower()))
            assert mapped is not None, f"Could not resolve baseline:{idx_rel} ({art}) to live Lean source"
            canon_rel = expected_lean_record_rel(mapped, sibling_set)
            assert canon_rel in by_rel, f"Missing relocated Lean record {canon_rel} for baseline:{idx_rel}"
            cur_rel, cur_doc = canon_rel, by_rel[canon_rel]

        if validate_companion_document(base_doc, idx_rel, require_json_raw_utf8=False) != []:
            assert idx_rel in PR557_REPAIRED_LEAN_HISTORIES, (
                f"Unexpected corrupted baseline record {idx_rel!r} outside PR557_REPAIRED_LEAN_HISTORIES"
            )
            repaired_pr557_blobs.append(idx_rel)
            pre_path = PR557_REPAIRED_LEAN_HISTORIES[idx_rel]["pre_pr557_path"]
            pre557_doc = json.loads(pre557_blobs[pre_path])
            lean_errors.extend(
                check_repaired_history_prefix(
                    base_doc,
                    cur_doc,
                    cur_rel,
                    baseline_rel=idx_rel,
                    recovered_baseline_doc=pre557_doc,
                )
            )
            continue
        lean_errors.extend(check_history_prefix_immutable(base_doc, cur_doc, cur_rel))
    assert set(repaired_pr557_blobs) == set(PR557_REPAIRED_LEAN_HISTORIES), (
        f"Expected exact 5 repaired baselines, got {repaired_pr557_blobs}"
    )
    assert lean_errors == [], f"Lean baseline history prefix mutations ({len(lean_errors)}): {lean_errors[:10]}"


@pytest.mark.tier5
def test_t5_f6_03_exact_float_prohibition_and_non_numeric_bounded(
    repo_root: Path,
    rust_records_loaded: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    by_source = rust_records_loaded["by_source"]
    exact_float_errs: list[str] = []
    non_numeric_unbounded: list[str] = []
    v2_errs: list[str] = []

    for src, (_, doc) in sorted(by_source.items()):
        cur_entry = _current_history_entry(doc, "scoring_history", "current_scoring")
        assert cur_entry is not None
        score_obj = cur_entry["record"]
        if score_obj.get("schema_version") == "2.0.0":
            lang = (score_obj.get("artifact") or {}).get("language")
            v2_errs.extend(validate_score_v2(score_obj, src, None, lang, require_complete=False))
        if not src.endswith(".rs"):
            continue
        src_text = (repo_root / src).read_text(encoding="utf-8")
        exact_float_errs.extend(check_exact_profile_float_usage(src_text, score_obj, src))
        if score_obj.get("profile") == "Non-Numeric":
            prod_text = mask_rust_cfg_test_blocks(strip_rust_comments_and_strings(src_text))
            if _RUST_FLOAT_RE.search(prod_text):
                lvl = score_obj.get("level")
                g2 = (score_obj.get("gates") or {}).get("G2")
                if lvl not in ("L1", "L2", "L3") and g2 not in ("D", "E"):
                    non_numeric_unbounded.append(f"{src}: level={lvl}, G2={g2}")

    for rec_rel, doc in sorted(lean_records_loaded["by_rel"].items()):
        cur_entry = _current_history_entry(doc, "scoring_history", "current_scoring")
        assert cur_entry is not None
        score_obj = cur_entry["record"]
        if score_obj.get("schema_version") == "2.0.0":
            v2_errs.extend(
                validate_score_v2(score_obj, doc["artifact"], None, "Lean 4", require_complete=False)
            )

    assert v2_errs == [], f"2.0.0 metadata/ceiling errors ({len(v2_errs)}): {v2_errs[:10]}"
    assert exact_float_errs == [], f"Exact+float C+ violations: {exact_float_errs}"
    assert non_numeric_unbounded == [], f"Non-Numeric+float unbounded violations: {non_numeric_unbounded}"


@pytest.mark.tier5
def test_t5_f7_04_lean_sorry_e_cap_and_incomplete_g4_null(
    repo_root: Path,
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
) -> None:
    sibling_set = set(lean_corpus["git_lean_all"])
    by_rel = lean_records_loaded["by_rel"]
    violations: list[str] = []

    for lean_rel in lean_corpus["lean_files"]:
        rec_rel = expected_lean_record_rel(lean_rel, sibling_set)
        doc = by_rel[rec_rel]
        cur_entry = _current_history_entry(doc, "scoring_history", "current_scoring")
        assert cur_entry is not None
        score_obj = cur_entry["record"]
        lean_text = (repo_root / lean_rel).read_text(encoding="utf-8")
        violations.extend(check_lean_sorry_and_incomplete_g4(lean_text, score_obj, lean_rel))

    assert violations == [], f"Lean sorry/incomplete-G4 violations ({len(violations)}): {violations[:10]}"


@pytest.mark.tier5
def test_t5_f7_f8_05_stray_lean_rust_records_retired_7_and_workspace_purity(
    repo_root: Path,
    lean_records_loaded: dict[str, Any],
) -> None:
    assert find_stray_lean_record_files(repo_root) == []
    assert len(lean_records_loaded["retired_by_rel"]) == 7
    assert find_stray_rust_record_files(repo_root) == []

    # Verify all 71 record.doc.yaml files map to existing code/rust/ sources
    records_root = repo_root / "governance/rust/records"
    doc_yamls = sorted(records_root.rglob("record.doc.yaml"))
    assert len(doc_yamls) == 71
    missing_doc_sources = [
        dp.relative_to(repo_root).as_posix()
        for dp in doc_yamls
        if not (repo_root / "code/rust" / dp.parent.relative_to(records_root)).is_file()
    ]
    assert missing_doc_sources == [], f"record.doc.yaml with missing sources: {missing_doc_sources}"

    residual = find_residual_cache_dirs(
        repo_root, (".", "code", "lean4", "dag", "governance/e2e_yaml_audit")
    )
    assert residual == [], f"Residual scratch/.pytest_cache dirs found: {residual}"
    teamwork_leaks = [
        sub
        for sub in (".", "code", "lean4", "dag", "governance")
        if ((repo_root if sub == "." else repo_root / sub) / ".agents/teamwork").exists()
    ]
    assert teamwork_leaks == [], f"Unexpected .agents/teamwork leaks: {teamwork_leaks}"


@pytest.mark.tier5
def test_t5_f6_f7_06_governance_check_binary_parity(
    repo_root: Path,
    rust_py_sources: dict[str, str],
    rust_records_loaded: dict[str, Any],
    lean_corpus: dict[str, Any],
    lean_records_loaded: dict[str, Any],
    gov_policy: dict[str, Any],
    gov_baseline: dict[str, Any],
) -> None:
    binary, candidates = find_governance_check_binary(repo_root)
    assert binary is not None, (
        "Missing prebuilt governance-check executable (set GOVERNANCE_CHECK_BIN, "
        f"CARGO_TARGET_DIR, or build into code/rust/target); checked: {candidates}"
    )

    list_proc = subprocess.run(
        [str(binary), "--root", str(repo_root), "list"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=True,
    )
    listed = [ln for ln in list_proc.stdout.splitlines() if ln.strip()]
    assert len(listed) == 8370

    check_proc = subprocess.run(
        [str(binary), "--root", str(repo_root), "check"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    lines = check_proc.stdout.splitlines()
    assert lines, "governance-check produced empty output"
    m = _GOVERNANCE_SUMMARY_RE.match(lines[0].strip())
    assert m is not None, f"Unexpected governance-check summary line: {lines[0]!r}"
    bin_checked, bin_pass, bin_gf, bin_bp, bin_fail = (int(x) for x in m.groups())
    assert bin_checked == 8370

    # Ensure zero non-floor/non-completeness structural errors in binary output
    bad_tags = ("[IO]", "[MISSING_COMPANION]", "[MALFORMED_JSON]", "[SCHEMA]", "[BINDING]", "[CONFLICT]")
    structural_lines = [ln for ln in lines[1:] if any(tag in ln for tag in bad_tags)]
    assert structural_lines == [], f"Unexpected structural errors from governance-check: {structural_lines[:10]}"

    # Compare exact parity with Python verify_source_governance across all 8,347 sources
    py_counts: Counter[str] = Counter()
    by_source = rust_records_loaded["by_source"]
    for src, src_sha in rust_py_sources.items():
        lang = "Rust" if src.endswith(".rs") else "Python"
        pair = by_source.get(src)
        rec_rel = pair[0] if pair else ""
        doc = pair[1] if pair else None
        outcome, _ = verify_source_governance(src, src_sha, lang, doc, rec_rel, gov_policy, gov_baseline)
        py_counts[outcome] += 1

    sibling_set = set(lean_corpus["git_lean_all"])
    by_rel = lean_records_loaded["by_rel"]
    for src, src_sha in lean_corpus["sha_by_rel"].items():
        rec_rel = expected_lean_record_rel(src, sibling_set)
        doc = by_rel.get(rec_rel)
        outcome, _ = verify_source_governance(src, src_sha, "Lean 4", doc, rec_rel, gov_policy, gov_baseline)
        py_counts[outcome] += 1

    assert (bin_pass, bin_gf, bin_bp, bin_fail) == (
        py_counts["Pass"],
        py_counts["Grandfathered"],
        py_counts["Boilerplate"],
        py_counts["Fail"],
    )
