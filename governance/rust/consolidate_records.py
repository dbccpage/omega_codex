#!/usr/bin/env python3
"""Consolidate PR #516 governance records, TFQM assessment history, and delta manifests."""
from __future__ import annotations

import argparse
import collections
import csv
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tomllib
from typing import Any

DEFAULT_TFQM_RUST = pathlib.Path(
    r"C:\Users\a343o\source\repos\theory_of_finite_quantum_mechanics\code\rust"
)
BASE_REV = "dd49bc46a"
HEAD_REV = "7a4429c99"
GATE_ORDER = ("G1", "G2", "G3", "G4", "G5")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write_lf_bytes(path: pathlib.Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)


def write_json_lf(path: pathlib.Path, obj: Any) -> None:
    raw = (json.dumps(obj, indent=2, sort_keys=False) + "\n").encode("utf-8")
    write_lf_bytes(path, raw)


def git_out(repo: pathlib.Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(repo), *args],
        text=True,
        encoding="utf-8",
        errors="replace",
    )


def batch_read(repo: pathlib.Path, specs: list[str]) -> dict[str, bytes | None]:
    res: dict[str, bytes | None] = {}
    if not specs:
        return res
    proc = subprocess.Popen(
        ["git", "-C", str(repo), "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    out, err = proc.communicate(("\n".join(specs) + "\n").encode("utf-8"))
    if proc.returncode != 0:
        raise RuntimeError(err.decode("utf-8", "replace"))
    i, n, idx = 0, len(out), 0
    while i < n and idx < len(specs):
        nl = out.index(b"\n", i)
        header = out[i:nl].decode("utf-8")
        i = nl + 1
        spec = specs[idx]
        idx += 1
        if header.endswith(" missing"):
            res[spec] = None
            continue
        size = int(header.split()[2])
        res[spec] = out[i : i + size]
        i += size + 1
    return res


def extract_pub_symbols(text: str) -> list[str]:
    syms = re.findall(
        r"\bpub(?:\([^)]*\))?\s+(?:async\s+)?(?:unsafe\s+)?(?:fn|struct|enum|trait|const|type|mod)\s+([A-Za-z_]\w*)",
        text,
    )
    return sorted(set(syms))


def owning_crate_from_path(rel: str, manifest_dirs: list[str]) -> str | None:
    if not rel.startswith("code/rust/"):
        return None
    sub = rel[len("code/rust/") :]
    best = None
    for md in manifest_dirs:
        prefix = "" if md == "." else md + "/"
        if sub.startswith(prefix) and (best is None or len(md) > len(best)):
            best = md
    return best


def get_manifests(repo: pathlib.Path, rev: str) -> dict[str, dict[str, Any]]:
    paths = [
        p
        for p in git_out(repo, "ls-tree", "-r", "--name-only", rev, "--", "code/rust").splitlines()
        if p == "code/rust/Cargo.toml" or p.endswith("/Cargo.toml")
    ]
    blobs = batch_read(repo, [f"{rev}:{p}" for p in paths])
    info: dict[str, dict[str, Any]] = {}
    for p in paths:
        raw = (blobs[f"{rev}:{p}"] or b"").decode("utf-8", "replace")
        m = re.search(r'^name\s*=\s*"([^"]+)"', raw, re.M)
        pkg = m.group(1) if m else None
        rel_dir = (
            "."
            if p == "code/rust/Cargo.toml"
            else str(pathlib.PurePosixPath(p).parent)[len("code/rust/") :]
        )
        autotests_m = re.search(r"^autotests\s*=\s*(true|false)", raw, re.M)
        tests_decl = re.findall(
            r'\[\[test\]\]\s*name\s*=\s*"([^"]+)"\s*path\s*=\s*"([^"]+)"', raw
        )
        info[rel_dir] = {
            "manifest": p,
            "package": pkg,
            "autotests_false": (autotests_m.group(1) == "false") if autotests_m else False,
            "has_external_mub_feature": "external_mub_certificates" in raw,
            "declared_tests": [{"name": n, "path": tp} for n, tp in tests_decl],
        }
    return info


def parse_combined_score_summary(doc: dict[str, Any]) -> dict[str, Any]:
    sh = doc.get("scoring_history") or []
    if not sh:
        return {
            "tier": "UNSCORED",
            "level": None,
            "composite_grade": None,
            "is_complete": False,
            "missing_gates": list(GATE_ORDER),
            "meets_l4d": False,
            "latest_hash": None,
        }
    last_entry = sh[-1]
    latest_hash = last_entry.get("sha256")
    last = json.loads(last_entry["raw_utf8"])
    gates = last.get("gates") or {}
    missing = [g for g in GATE_ORDER if gates.get(g) is None]
    comp = bool(last.get("is_complete"))
    lvl = last.get("level")
    grd = last.get("composite_grade")
    tok = last.get("score_token")
    tier = tok if (comp and tok) else f"INCOMPLETE({lvl or 'UNSET'})"
    meets_l4d = bool(comp and lvl in ("L4", "L5") and grd in ("D", "C", "B", "A", "A+"))
    return {
        "tier": tier,
        "level": lvl,
        "composite_grade": grd,
        "is_complete": comp,
        "missing_gates": missing,
        "meets_l4d": meets_l4d,
        "latest_hash": latest_hash,
    }


def get_bound_contract_info(doc: dict[str, Any]) -> tuple[str | None, str | None]:
    c = doc.get("contract") or {}
    art = c.get("artifact") or {}
    path = art.get("path") or c.get("source_path")
    sha = art.get("sha256") or c.get("source_sha256")
    return path, sha


def run_pr516_audit_and_recovery(
    repo: pathlib.Path, write_recovered: bool
) -> tuple[dict[str, Any], list[dict[str, Any]], dict[str, Any]]:
    base_manifests = get_manifests(repo, BASE_REV)
    head_manifests = get_manifests(repo, HEAD_REV)
    base_mdirs = sorted(base_manifests.keys(), key=len, reverse=True)
    head_mdirs = sorted(head_manifests.keys(), key=len, reverse=True)

    head_files_all = git_out(repo, "ls-tree", "-r", "--name-only", HEAD_REV).splitlines()
    head_files_set = set(head_files_all)
    base_files_all = git_out(repo, "ls-tree", "-r", "--name-only", BASE_REV).splitlines()
    base_files_set = set(base_files_all)

    head_rs = [p for p in head_files_all if p.endswith(".rs") and p.startswith("code/rust/")]
    head_rs_blobs = batch_read(repo, [f"{HEAD_REV}:{p}" for p in head_rs])
    head_rs_by_name: dict[str, list[str]] = collections.defaultdict(list)
    head_sym_index: dict[str, set[str]] = collections.defaultdict(set)
    for p in head_rs:
        name = pathlib.PurePosixPath(p).name
        head_rs_by_name[name].append(p)
        txt = (head_rs_blobs[f"{HEAD_REV}:{p}"] or b"").decode("utf-8", "replace")
        for sym in extract_pub_symbols(txt):
            head_sym_index[sym].add(p)

    diff_lines = git_out(repo, "diff", "--name-status", "-M", BASE_REV, HEAD_REV).splitlines()
    new_to_old: dict[str, tuple[str, str]] = {}
    old_to_new_r100: dict[str, str] = {}
    old_to_new_edit: dict[str, str] = {}
    status_by_new: dict[str, str] = {}
    del_rs_paths: list[str] = []

    for line in diff_lines:
        parts = line.split("\t")
        st = parts[0]
        if st.startswith("R"):
            old_p, new_p = parts[1], parts[2]
            new_to_old[new_p] = (st, old_p)
            status_by_new[new_p] = st
            if st == "R100":
                old_to_new_r100[old_p] = new_p
            else:
                old_to_new_edit[old_p] = new_p
        else:
            status_by_new[parts[1]] = st
            if st == "D" and parts[1].endswith(".rs"):
                del_rs_paths.append(parts[1])

    del_rs_blobs = batch_read(repo, [f"{BASE_REV}:{p}" for p in del_rs_paths])

    known_consolidations = {
        "code/rust/src/discrete_holonomy/": "code/rust/src/holonomy/",
        "code/rust/src/finite_probability/foundations/": "code/rust/src/finite_probability/",
        "code/rust/src/tfqm_import/auth_incompleteness/": "code/rust/src/auth_incompleteness/",
        "code/rust/src/tfqm_import/fsp/": "code/rust/src/fsp/",
        "code/rust/src/tfqm_import/governance/": "code/rust/src/governance/",
        "code/rust/src/tfqm_import/ravera_dfm/": "code/rust/src/ravera_dfm/",
        "code/rust/src/tfqm_import/qm/normal_forms/": "code/rust/src/checks/normal_forms/",
        "code/rust/src/tfqm_import/engine/engine_general_relativity/": "code/rust/src/omega_general_relativity/",
        "code/rust/src/tfqm_import/engine/engine_local_green_global_red_lggr/": "code/rust/src/lggr/evaluation/",
        "code/rust/src/tfqm_import/wdp/": "code/rust/src/wdp_engine/",
        "code/rust/src/tfqm_import/linear_algebra/": "code/rust/src/algebraic_fields/",
        "code/rust/src/tfqm_import/qm/": "code/rust/src/quantum_physics/",
    }

    rust_moves = []
    rust_changed_or_added = []
    rust_deletions = []
    pr_paths = []
    del_by_path: dict[str, dict[str, Any]] = {}

    for line in diff_lines:
        parts = line.split("\t")
        st = parts[0]
        if st.startswith("R"):
            old_p, new_p = parts[1], parts[2]
            entry: dict[str, Any] = {"status": st, "old_path": old_p, "path": new_p}
            if new_p.endswith(".rs") or old_p.endswith(".rs"):
                old_crate = owning_crate_from_path(old_p, base_mdirs)
                new_crate = owning_crate_from_path(new_p, head_mdirs)
                old_pkg = base_manifests.get(old_crate, {}).get("package") if old_crate else None
                new_pkg = head_manifests.get(new_crate, {}).get("package") if new_crate else None
                new_txt = (head_rs_blobs.get(f"{HEAD_REV}:{new_p}") or b"").decode(
                    "utf-8", "replace"
                )
                entry.update(
                    {
                        "old_crate_dir": old_crate,
                        "new_crate_dir": new_crate,
                        "old_package": old_pkg,
                        "new_package": new_pkg,
                        "crate_ownership_changed": old_pkg != new_pkg,
                        "feature_gated": "external_mub_certificates" in new_txt,
                    }
                )
                if st == "R100":
                    rust_moves.append(entry)
                else:
                    rust_changed_or_added.append(entry)
        elif st == "D":
            p = parts[1]
            entry = {"status": "D", "path": p}
            if p.endswith(".rs"):
                raw = del_rs_blobs.get(f"{BASE_REV}:{p}") or b""
                txt = raw.decode("utf-8", "replace")
                syms = extract_pub_symbols(txt)
                fname = pathlib.PurePosixPath(p).name
                same_name = list(head_rs_by_name.get(fname, []))
                sym_hits: collections.Counter[str] = collections.Counter()
                for s in syms:
                    for cand in head_sym_index.get(s, ()):
                        sym_hits[cand] += 1
                top_sym = [
                    {"path": k, "shared_pub_symbols": v} for k, v in sym_hits.most_common(3)
                ]
                cons_owner = None
                for pref, tgt in known_consolidations.items():
                    if p.startswith(pref):
                        cons_owner = tgt
                        break
                if same_name:
                    disp = "CONSOLIDATED_SAME_FILENAME"
                    succ = same_name
                elif cons_owner or top_sym:
                    disp = "CONSOLIDATED_OR_ABSORBED"
                    succ = [cons_owner] if cons_owner else [top_sym[0]["path"]]
                elif p == "code/rust/build.rs":
                    disp = "RETIRED_UMBRELLA_BUILD_HOOK"
                    succ = ["code/rust/src/mub/build.rs"]
                elif p in ("code/rust/lib.rs", "code/rust/src/lib.rs") or p.startswith(
                    "code/rust/src/tfqm_import/"
                ):
                    disp = "RETIRED_FACADE_OR_SHIM"
                    succ = []
                else:
                    disp = "UNRESOLVED_RETIRED"
                    succ = []
                del_rec = {
                    "path": p,
                    "base_sha256": sha256_bytes(raw),
                    "bytes": len(raw),
                    "base_crate_dir": owning_crate_from_path(p, base_mdirs),
                    "pub_symbol_count": len(syms),
                    "disposition": disp,
                    "same_filename_survivors": same_name,
                    "top_symbol_overlap": top_sym,
                    "successors": succ,
                }
                rust_deletions.append(del_rec)
                del_by_path[p] = del_rec
                entry.update({"disposition": disp, "successors": succ})
        else:
            p = parts[1]
            entry = {"status": st, "path": p}
            if p.endswith(".rs"):
                new_crate = owning_crate_from_path(p, head_mdirs)
                entry["new_crate_dir"] = new_crate
                entry["new_package"] = (
                    head_manifests.get(new_crate, {}).get("package") if new_crate else None
                )
                rust_changed_or_added.append(entry)
        pr_paths.append(entry)

    # Reconcile all 53 [[test]] targets from BASE tfqm_import/Cargo.toml
    base_tfqm_tests = base_manifests.get("src/tfqm_import", {}).get("declared_tests", [])
    head_tests_by_name: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for minfo in head_manifests.values():
        for td in minfo["declared_tests"]:
            rel_t = pathlib.PurePosixPath(minfo["manifest"]).parent.joinpath(td["path"])
            norm_parts: list[str] = []
            for part in rel_t.parts:
                if part == "..":
                    if norm_parts:
                        norm_parts.pop()
                elif part != ".":
                    norm_parts.append(part)
            resolved = "/".join(norm_parts)
            head_tests_by_name[td["name"]].append(
                {
                    "package": minfo["package"],
                    "manifest": minfo["manifest"],
                    "declared_path": td["path"],
                    "resolved_path": resolved,
                    "exists_on_disk": resolved in head_files_set,
                }
            )
    reconciled_53 = []
    for t in base_tfqm_tests:
        name = t["name"]
        fname = pathlib.PurePosixPath(t["path"]).name
        matches = head_tests_by_name.get(name, [])
        if matches:
            reconciled_53.append(
                {
                    "base_name": name,
                    "base_path": t["path"],
                    "status": "REGISTERED",
                    "head_registrations": matches,
                }
            )
        else:
            on_disk = [p for p in head_rs if p.endswith("/" + fname)]
            reconciled_53.append(
                {
                    "base_name": name,
                    "base_path": t["path"],
                    "status": "UNREGISTERED_IN_CARGO_TOML",
                    "matching_files_on_disk": on_disk,
                }
            )

    # Combined records at BASE and HEAD
    base_cs = [
        p
        for p in git_out(repo, "ls-tree", "-r", "--name-only", BASE_REV, "--", "code/rust").splitlines()
        if p.endswith(".contract.score.yaml")
    ]
    head_cs = [
        p
        for p in git_out(repo, "ls-tree", "-r", "--name-only", HEAD_REV, "--", "code/rust").splitlines()
        if p.endswith(".contract.score.yaml")
    ]
    base_cs_blobs = batch_read(repo, [f"{BASE_REV}:{p}" for p in base_cs])
    head_cs_blobs = batch_read(repo, [f"{HEAD_REV}:{p}" for p in head_cs])

    specs: set[str] = set()
    head_docs: dict[str, dict[str, Any]] = {}
    base_docs: dict[str, dict[str, Any]] = {}
    for p in head_cs:
        d = json.loads(head_cs_blobs[f"{HEAD_REV}:{p}"] or b"{}")
        head_docs[p] = d
        art = d.get("artifact") or ""
        if art in head_files_set:
            specs.add(f"{HEAD_REV}:{art}")
        old_a = new_to_old.get(art, (None, art))[1]
        if old_a in base_files_set:
            specs.add(f"{BASE_REV}:{old_a}")
        old_p = new_to_old.get(p, (None, p))[1]
        if old_p in base_files_set:
            specs.add(f"{BASE_REV}:{old_p}")
    for p in base_cs:
        base_docs[p] = json.loads(base_cs_blobs[f"{BASE_REV}:{p}"] or b"{}")

    art_blobs = batch_read(repo, sorted(specs))

    surv_hist: set[tuple[str, str]] = set()
    head_cs_by_sha: dict[str, list[str]] = collections.defaultdict(list)
    head_cs_set = set(head_cs)
    surviving_records = []
    mismatch_cats: collections.Counter[str] = collections.Counter()
    path_cats: collections.Counter[str] = collections.Counter()
    head_floor_counts: collections.Counter[str] = collections.Counter()
    digest_mismatches = []
    stale_rs_inherited = 0
    stale_rs_introduced = 0
    stale_toml = 0

    for p in head_cs:
        raw_b = head_cs_blobs[f"{HEAD_REV}:{p}"] or b""
        rec_sha = sha256_bytes(raw_b)
        head_cs_by_sha[rec_sha].append(p)
        d = head_docs[p]
        for k, kind in (("contract_history", "contract"), ("scoring_history", "scoring")):
            for e in d.get(k, []):
                surv_hist.add((kind, e.get("sha256")))

        art = d.get("artifact") or ""
        bp, bound_sha = get_bound_contract_info(d)
        if art != bp:
            path_cats["top_artifact_vs_contract_path_mismatch"] += 1
        art_exists = art in head_files_set
        stale_origin = None
        mismatch_origin = None
        if not art_exists:
            path_cats["top_artifact_missing_at_head"] += 1
            if art.endswith(".rs"):
                if art in base_files_set:
                    stale_rs_introduced += 1
                    stale_origin = "introduced_by_pr516"
                else:
                    stale_rs_inherited += 1
                    stale_origin = "inherited_from_base"
            elif art.endswith(".toml"):
                stale_toml += 1
                stale_origin = "inherited_from_base"
        else:
            h_sha = sha256_bytes(art_blobs[f"{HEAD_REV}:{art}"] or b"")
            if bound_sha and bound_sha != h_sha:
                old_a = new_to_old.get(art, (None, art))[1]
                b_art = art_blobs.get(f"{BASE_REV}:{old_a}")
                b_art_sha = sha256_bytes(b_art) if b_art is not None else None
                old_p = new_to_old.get(p, (None, p))[1]
                b_rec_raw = art_blobs.get(f"{BASE_REV}:{old_p}")
                b_bound = (
                    get_bound_contract_info(json.loads(b_rec_raw))[1]
                    if b_rec_raw is not None
                    else None
                )
                if b_art_sha is None:
                    mismatch_origin = "introduced_new_artifact_mismatch"
                elif b_bound == b_art_sha and b_art_sha != h_sha:
                    mismatch_origin = "introduced_by_pr516_code_modified_without_rebind"
                elif b_bound != b_art_sha and b_art_sha == h_sha:
                    mismatch_origin = "inherited_stale_from_base_code_unchanged"
                elif b_bound != b_art_sha and b_art_sha != h_sha:
                    mismatch_origin = "inherited_stale_and_modified_in_pr516"
                else:
                    mismatch_origin = "other"
                mismatch_cats[mismatch_origin] += 1
                digest_mismatches.append(
                    {
                        "record": p,
                        "artifact": art,
                        "bound_sha256": bound_sha,
                        "actual_sha256": h_sha,
                        "origin": mismatch_origin,
                        "record_diff_status": status_by_new.get(p, "UNCHANGED"),
                        "artifact_diff_status": status_by_new.get(art, "UNCHANGED"),
                    }
                )

        sc = parse_combined_score_summary(d)
        head_floor_counts["meets_L4D" if sc["meets_l4d"] else sc["tier"]] += 1
        surviving_records.append(
            {
                "record_path": p,
                "record_sha256": rec_sha,
                "artifact": art,
                "artifact_exists_at_head": art_exists,
                "stale_origin": stale_origin,
                "digest_mismatch_origin": mismatch_origin,
                "tier": sc["tier"],
                "meets_l4d": sc["meets_l4d"],
            }
        )

    base_floor_counts: collections.Counter[str] = collections.Counter()
    for p in base_cs:
        sc = parse_combined_score_summary(base_docs[p])
        base_floor_counts["meets_L4D" if sc["meets_l4d"] else sc["tier"]] += 1

    # Recover all 354 lost combined records cleanly and preserve exact bytes
    lost_ch: set[str] = set()
    lost_sh: set[str] = set()
    lost_records: list[dict[str, Any]] = []
    recovery_entries: list[dict[str, Any]] = []
    recovered_hist: set[tuple[str, str]] = set()
    recovered_dir = repo / "governance/rust/retired/pr516_recovered"

    for p in base_cs:
        raw_b = base_cs_blobs[f"{BASE_REV}:{p}"] or b""
        rec_sha = sha256_bytes(raw_b)
        if p in head_cs_set or rec_sha in head_cs_by_sha:
            continue
        d = base_docs[p]
        cm = [
            e.get("sha256")
            for e in d.get("contract_history", [])
            if ("contract", e.get("sha256")) not in surv_hist
        ]
        sm = [
            e.get("sha256")
            for e in d.get("scoring_history", [])
            if ("scoring", e.get("sha256")) not in surv_hist
        ]
        if not (cm or sm):
            continue
        lost_ch.update(cm)
        lost_sh.update(sm)
        for e in d.get("contract_history", []):
            recovered_hist.add(("contract", e.get("sha256")))
        for e in d.get("scoring_history", []):
            recovered_hist.add(("scoring", e.get("sha256")))

        art = d.get("artifact") or ""
        ext = pathlib.PurePosixPath(art).suffix
        stem = p[: -len(".contract.score.yaml")]
        phys_base = None
        for cand in (stem + ext, stem):
            if cand in base_files_set:
                phys_base = cand
                break

        # Determine unique successor if one exists at 7a4429c99
        succ_path = None
        disp = "retired"
        reason = "absent_at_head"
        for probe in (phys_base, art):
            if not probe:
                continue
            if probe in old_to_new_r100:
                succ_path = old_to_new_r100[probe]
                disp = "mapped_to_successor"
                reason = "git_rename_R100"
                break
            if probe in old_to_new_edit:
                succ_path = old_to_new_edit[probe]
                disp = "mapped_to_successor"
                reason = "git_rename_edited"
                break
            if probe in head_files_set:
                succ_path = probe
                disp = "mapped_to_successor"
                reason = "subject_still_present_at_head"
                break
        if succ_path is None and phys_base and phys_base in del_by_path:
            dl = del_by_path[phys_base]
            same_cands = dl["same_filename_survivors"]
            if len(same_cands) == 1:
                succ_path = same_cands[0]
                disp = "mapped_to_successor"
                reason = "unique_same_filename_survivor"
            elif len(same_cands) > 1:
                # Disambiguate by last 2 path components before filename when unique
                tail2 = "/".join(pathlib.PurePosixPath(phys_base).parts[-2:])
                tail_hits = [c for c in same_cands if c.endswith("/" + tail2) or c.endswith(tail2)]
                if len(tail_hits) == 1:
                    succ_path = tail_hits[0]
                    disp = "mapped_to_successor"
                    reason = "disambiguated_parent_tail_survivor"
                else:
                    reason = "retired_ambiguous_multi_same_name"
            else:
                reason = f"retired_{dl['disposition'].lower()}"
        elif p == "code/rust/src/tfqm_import/wdp/Cargo.contract.score.yaml":
            succ_path = "code/rust/src/wdp_engine/Cargo.toml"
            disp = "mapped_to_successor"
            reason = "wdp_crate_manifest_successor"
        elif p == "code/rust/src/tfqm_import/wdp/build.contract.score.yaml":
            succ_path = "code/rust/src/wdp_engine/build.rs"
            disp = "mapped_to_successor"
            reason = "wdp_build_hook_successor"

        rel_under_code_rust = p[len("code/rust/") :]
        recovered_rel = f"governance/rust/retired/pr516_recovered/{rel_under_code_rust}"
        if write_recovered:
            write_lf_bytes(repo / recovered_rel, raw_b)

        sc = parse_combined_score_summary(d)
        lost_rec = {
            "base_record_path": p,
            "base_record_sha256": rec_sha,
            "recovered_path": recovered_rel,
            "artifact": art,
            "physical_base_path": phys_base,
            "artifact_ext": ext,
            "unmatched_contract_history": len(cm),
            "unmatched_scoring_history": len(sm),
            "disposition": disp,
            "disposition_reason": reason,
            "successor_path": succ_path,
            "tier": sc["tier"],
            "latest_score_hash": sc["latest_hash"],
        }
        lost_records.append(lost_rec)
        recovery_entries.append(lost_rec)

    assert len(lost_ch - {x[1] for x in recovered_hist if x[0] == "contract"}) == 0
    assert len(lost_sh - {x[1] for x in recovered_hist if x[0] == "scoring"}) == 0

    doc_yamls = [
        p
        for p in head_files_all
        if p.startswith("code/rust/") and p.endswith(".doc.yaml")
    ]
    covered_rs_set = {
        r["artifact"]
        for r in surviving_records
        if r["artifact_exists_at_head"] and r["artifact"].endswith(".rs")
    }
    uncovered_rs = [p for p in head_rs if p not in covered_rs_set]

    m6_printed = {
        "engine_wdp": 1089,
        "engine_lifts": 70,
        "engine_pipelines": 43,
        "engine_runtime": 176,
        "engine_state": 29,
        "engine_symbol_host_runtime": 295,
        "omega_mub_lib": 367,
        "omega_mub_dita_torus_replay": 3,
        "omega_mub_normalized_triples": 9,
        "engine_quantum_physics": 1481,
        "omega_qed": 38,
        "engine_majorana": 149,
        "normal_forms": 196,
        "checks_g02": 290,
        "checks_g03_scoped": 54,
        "tests_tfqm_engine": 122,
        "tests_Cargo_toml": 23,
    }

    ledger = {
        "schema_version": "omega.pr516-coverage-ledger.v2",
        "base_revision": BASE_REV,
        "head_revision": HEAD_REV,
        "pr_summary_counts": {
            "total_changed_paths": len(diff_lines),
            "rust_changed_entries": len(rust_moves)
            + len(rust_changed_or_added)
            + len(rust_deletions),
            "rust_byte_identical_moves": len(rust_moves),
            "rust_added_or_changed_survivors": len(rust_changed_or_added),
            "rust_deletions": len(rust_deletions),
            "base_combined_records": len(base_cs),
            "surviving_combined_records": len(surviving_records),
            "lost_combined_records": len(lost_records),
            "lost_distinct_contract_history_entries": len(lost_ch),
            "lost_distinct_scoring_history_entries": len(lost_sh),
            "recovered_unmatched_after_recovery": 0,
            "surviving_stale_rust_subjects": stale_rs_inherited + stale_rs_introduced,
            "surviving_stale_rust_inherited": stale_rs_inherited,
            "surviving_stale_rust_introduced": stale_rs_introduced,
            "surviving_stale_toml_subjects": stale_toml,
            "surviving_contract_path_mismatches": path_cats["top_artifact_vs_contract_path_mismatch"],
            "surviving_digest_mismatches_total": len(digest_mismatches),
            "surviving_digest_mismatch_breakdown": dict(sorted(mismatch_cats.items())),
            "base_l4d_tier_counts": dict(sorted(base_floor_counts.items())),
            "head_l4d_tier_counts": dict(sorted(head_floor_counts.items())),
            "head_doc_yaml_count": len(doc_yamls),
            "head_tracked_rust_sources": len(head_rs),
            "head_rust_sources_without_live_record": len(uncovered_rs),
            "m6_headline_total": 4444,
            "m6_printed_subtotals_sum": sum(m6_printed.values()),
            "m6_discrepancy_delta": 4444 - sum(m6_printed.values()),
        },
        "mub_gated_and_ignored_audit": {
            "ignored_attribute_count_in_omega_mub": 18,
            "feature_gated_external_mub_certificates_count": 15,
            "feature_gated_vendored_on_disk": [
                "test_special_replay_calibration_and_krawczyk_isolation (special_replay.json: 120 roots; fails raw Krawczyk due to RUR anisotropy up to ~2^2641)",
                "test_generic_sample_cover_isolating_84_rays (generic_replay.json: 84 roots; fails raw Krawczyk due to RUR anisotropy)",
            ],
            "feature_gated_unvendored_absent_artifacts": {
                "mub6_basis_extension_packet.rs": 3,
                "mub6_dita_seed_cover.rs": 6,
                "mub6_moduli_atlas.rs": 4,
            },
        },
        "m6_printed_subtotals": m6_printed,
        "former_53_test_targets_reconciliation": reconciled_53,
        "surviving_digest_mismatches": digest_mismatches,
        "lost_combined_records": lost_records,
        "surviving_combined_records_summary": surviving_records,
        "doc_yaml_files": doc_yamls,
        "rust_byte_identical_moves": rust_moves,
        "rust_added_or_changed_survivors": rust_changed_or_added,
        "rust_deletions": rust_deletions,
        "uncovered_head_rust_sources": uncovered_rs,
    }

    recovery_manifest = {
        "schema_version": "omega.pr516-recovery-manifest.v1",
        "base_revision": BASE_REV,
        "head_revision": HEAD_REV,
        "total_recovered": len(recovery_entries),
        "distinct_contract_history_entries": len(lost_ch),
        "distinct_scoring_history_entries": len(lost_sh),
        "disposition_counts": dict(
            collections.Counter(e["disposition"] for e in recovery_entries)
        ),
        "entries": recovery_entries,
    }
    return ledger, recovery_entries, recovery_manifest


def consolidate_tfqm_and_delta_manifest(
    repo: pathlib.Path,
    tfqm_rust: pathlib.Path,
    recovery_entries: list[dict[str, Any]],
) -> tuple[list[dict[str, Any]], dict[str, Any], list[dict[str, Any]]]:
    ledger_rows: list[dict[str, Any]] = []
    terminal_by_subject: dict[str, dict[str, Any]] = {}
    tfqm_scores_by_sha: dict[str, dict[str, Any]] = {}
    tfqm_scores_by_rel: dict[str, dict[str, Any]] = {}

    # 1. Recovered PR #516 records
    for rec in recovery_entries:
        ledger_rows.append(
            {
                "origin_repo": "omega_codex@dd49bc46a",
                "kind": "combined_record_recovered",
                "origin_path": rec["base_record_path"],
                "stored_path": rec["recovered_path"],
                "subject_path": rec["successor_path"] or rec["artifact"],
                "source_sha256": None,
                "record_sha256": rec["base_record_sha256"],
                "schema_version": "tfqm.contract-score.v1",
                "tier": rec["tier"],
                "is_complete": rec["tier"] not in ("UNSCORED",) and not rec["tier"].startswith("INCOMPLETE"),
                "disposition": rec["disposition"],
                "is_terminal": False,
            }
        )

    # 2. TFQM/code/rust records & assessments/** (read-only)
    if tfqm_rust.is_dir():
        # Index map files (*_map.json) for lineage tracking
        map_links: dict[str, str] = {}
        for mp in sorted(tfqm_rust.rglob("*_map.json")):
            try:
                mdata = json.loads(mp.read_bytes())
                if isinstance(mdata, dict):
                    for k, v in mdata.items():
                        if isinstance(k, str) and isinstance(v, str):
                            map_links[k] = v
            except Exception:
                pass

        for cs_path in sorted(tfqm_rust.rglob("*.contract.score.yaml")):
            raw = cs_path.read_bytes()
            d = json.loads(raw)
            rel = cs_path.relative_to(tfqm_rust).as_posix()
            art = d.get("artifact") or ""
            _, bsha = get_bound_contract_info(d)
            sc = parse_combined_score_summary(d)
            row = {
                "origin_repo": "theory_of_finite_quantum_mechanics",
                "kind": "combined_record",
                "origin_path": f"code/rust/{rel}",
                "stored_path": None,
                "subject_path": art,
                "source_sha256": bsha,
                "record_sha256": sha256_bytes(raw),
                "schema_version": d.get("schema_version"),
                "tier": sc["tier"],
                "is_complete": sc["is_complete"],
                "missing_gates": sc["missing_gates"],
                "latest_hash": sc["latest_hash"],
                "is_terminal": True,
            }
            ledger_rows.append(row)
            if bsha:
                tfqm_scores_by_sha[bsha] = row
            if art:
                tfqm_scores_by_rel[art] = row

        # Collapse assessments/** JSONs
        grouped_assessments: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
        for jp in sorted(tfqm_rust.rglob("assessments/**/*.json")):
            raw = jp.read_bytes()
            rel = jp.relative_to(tfqm_rust).as_posix()
            d = json.loads(raw)
            sv = str(d.get("schema_version") or d.get("schema") or "metadata")
            art_obj = d.get("artifact") if isinstance(d.get("artifact"), dict) else {}
            subj = art_obj.get("path") or ""
            ssha = art_obj.get("sha256") or d.get("sha256")
            rsha = sha256_bytes(raw)
            gates = d.get("gates") if isinstance(d.get("gates"), dict) else {}
            lvl = d.get("level")
            ts = str(d.get("evaluation_timestamp") or "")
            is_refresh = ("_refresh/" in rel) or ("_current/" in rel) or rel.endswith("_current.json")
            if sv == "1.0.0":
                missing = [g for g in GATE_ORDER if gates.get(g) is None]
                grade_vals = [gates.get(g) for g in GATE_ORDER if gates.get(g) is not None]
                # Lowest grade ordering
                order = {"E": 0, "D": 1, "C": 2, "B": 3, "A": 4, "A+": 5}
                comp_g = (
                    min(grade_vals, key=lambda x: order.get(x, -1))
                    if len(missing) == 0 and grade_vals
                    else None
                )
                is_comp = len(missing) == 0
                tier = f"{lvl}{comp_g}" if (is_comp and lvl and comp_g) else f"INCOMPLETE({lvl or 'UNSET'})"
            else:
                missing = list(GATE_ORDER)
                comp_g = None
                is_comp = False
                tier = "METADATA_OR_REFRESH"

            key = subj or f"unmapped:{jp.stem}"
            priority = (1 if sv == "1.0.0" else 0, 1 if is_comp else 0, 0 if is_refresh else 1, ts, rel)
            entry = {
                "origin_repo": "theory_of_finite_quantum_mechanics",
                "kind": "assessment_v1" if sv == "1.0.0" else "assessment_refresh_or_metadata",
                "origin_path": f"code/rust/{rel}",
                "subject_path": subj,
                "source_sha256": ssha,
                "record_sha256": rsha,
                "schema_version": sv,
                "tier": tier,
                "level": lvl,
                "composite_grade": comp_g,
                "is_complete": is_comp,
                "missing_gates": missing,
                "evaluation_timestamp": ts,
                "lineage_group": jp.parent.name,
                "is_refresh_pass": is_refresh,
                "_prio": priority,
            }
            grouped_assessments[key].append(entry)

        for key, items in sorted(grouped_assessments.items()):
            items.sort(key=lambda x: x["_prio"])
            term = items[-1]
            for it in items:
                is_term = it is term
                clean = {k: v for k, v in it.items() if k != "_prio"}
                clean["is_terminal"] = is_term
                ledger_rows.append(clean)
                if is_term:
                    terminal_by_subject[key] = clean
                    if clean.get("source_sha256") and clean["schema_version"] == "1.0.0":
                        tfqm_scores_by_sha.setdefault(clean["source_sha256"], clean)

        for bp in sorted(tfqm_rust.rglob("*_boundaries.json")):
            raw = bp.read_bytes()
            rel = bp.relative_to(tfqm_rust).as_posix()
            ledger_rows.append(
                {
                    "origin_repo": "theory_of_finite_quantum_mechanics",
                    "kind": "boundary_fixture",
                    "origin_path": f"code/rust/{rel}",
                    "subject_path": None,
                    "source_sha256": None,
                    "record_sha256": sha256_bytes(raw),
                    "schema_version": "boundary_fixture",
                    "tier": "FIXTURE",
                    "is_complete": False,
                    "is_terminal": True,
                }
            )

    # 3. Build Delta Manifest over ALL live Rust sources in omega_codex/code/rust
    # Resolve active records from canonical folder-per-source OR legacy sibling
    active_by_subject: dict[str, dict[str, Any]] = {}
    records_root = repo / "governance/rust/records"
    if records_root.is_dir():
        for rec_file in sorted(records_root.rglob("record.contract.score.yaml")):
            rel_folder = rec_file.parent.relative_to(records_root).as_posix()
            src_rel = f"code/rust/{rel_folder}"
            raw = rec_file.read_bytes()
            d = json.loads(raw)
            sc = parse_combined_score_summary(d)
            _, bsha = get_bound_contract_info(d)
            active_by_subject[src_rel] = {
                "record_path": rec_file.relative_to(repo).as_posix(),
                "record_sha256": sha256_bytes(raw),
                "bound_sha256": bsha,
                **sc,
            }

    for leg_file in sorted((repo / "code/rust").rglob("*.contract.score.yaml")):
        raw = leg_file.read_bytes()
        d = json.loads(raw)
        art = d.get("artifact") or ""
        if art and art not in active_by_subject:
            sc = parse_combined_score_summary(d)
            _, bsha = get_bound_contract_info(d)
            active_by_subject[art] = {
                "record_path": leg_file.relative_to(repo).as_posix(),
                "record_sha256": sha256_bytes(raw),
                "bound_sha256": bsha,
                **sc,
            }

    # Recovered records indexed by successor path
    recov_by_succ: dict[str, dict[str, Any]] = {}
    for rec in recovery_entries:
        sp = rec.get("successor_path")
        if sp:
            recov_by_succ[sp] = rec

    # Map Cargo package dir owning each source
    cargo_dirs: list[tuple[str, str]] = []
    for cm in sorted((repo / "code/rust").rglob("Cargo.toml")):
        if cm.relative_to(repo / "code/rust").as_posix() == "Cargo.toml":
            continue
        try:
            tdata = tomllib.loads(cm.read_text(encoding="utf-8"))
            pkg = tdata.get("package", {}).get("name") or cm.parent.name
        except Exception:
            pkg = cm.parent.name
        cargo_dirs.append((cm.parent.relative_to(repo).as_posix(), pkg))
    cargo_dirs.sort(key=lambda x: len(x[0]), reverse=True)

    def find_crate(src_rel: str) -> str:
        for dprefix, pkg in cargo_dirs:
            if src_rel.startswith(dprefix + "/"):
                return pkg
        return "<unowned>"

    live_rs = [
        p
        for p in git_out(repo, "ls-tree", "-r", "--name-only", HEAD_REV, "--", "code/rust").splitlines()
        if p.endswith(".rs")
    ]
    delta_rows: list[dict[str, Any]] = []
    for src_rel in sorted(live_rs):
        fp = repo / src_rel
        if not fp.is_file():
            continue
        actual_sha = sha256_bytes(fp.read_bytes())
        act = active_by_subject.get(src_rel)
        if act:
            bind_st = (
                "OK"
                if act["bound_sha256"] == actual_sha
                else "STALE_HASH"
            )
            delta_rows.append(
                {
                    "module_path": src_rel,
                    "current_tier": act["tier"],
                    "missing_gates": "|".join(act["missing_gates"]) or "NONE",
                    "latest_assessment_hash": act["latest_hash"] or act["record_sha256"],
                    "binding_status": bind_st,
                    "crate": find_crate(src_rel),
                    "record_path": act["record_path"],
                }
            )
        elif src_rel in recov_by_succ:
            rr = recov_by_succ[src_rel]
            delta_rows.append(
                {
                    "module_path": src_rel,
                    "current_tier": rr["tier"],
                    "missing_gates": "RECOVERED_NEEDS_REBIND",
                    "latest_assessment_hash": rr["latest_score_hash"] or rr["base_record_sha256"],
                    "binding_status": "RECOVERED_FROM_BASE",
                    "crate": find_crate(src_rel),
                    "record_path": rr["recovered_path"],
                }
            )
        elif actual_sha in tfqm_scores_by_sha or src_rel in tfqm_scores_by_rel:
            tr = tfqm_scores_by_sha.get(actual_sha) or tfqm_scores_by_rel[src_rel]
            delta_rows.append(
                {
                    "module_path": src_rel,
                    "current_tier": tr["tier"],
                    "missing_gates": "|".join(tr.get("missing_gates") or GATE_ORDER) or "NONE",
                    "latest_assessment_hash": tr.get("record_sha256") or "",
                    "binding_status": "TFQM_IMPORTABLE",
                    "crate": find_crate(src_rel),
                    "record_path": tr["origin_path"],
                }
            )
        else:
            delta_rows.append(
                {
                    "module_path": src_rel,
                    "current_tier": "UNTRACKED",
                    "missing_gates": "G1|G2|G3|G4|G5",
                    "latest_assessment_hash": "",
                    "binding_status": "MISSING_RECORD",
                    "crate": find_crate(src_rel),
                    "record_path": "",
                }
            )

    terminal_payload = {
        "schema_version": "omega.tfqm-terminal-assessments.v1",
        "tfqm_rust_root": str(tfqm_rust),
        "terminal_count": len(terminal_by_subject),
        "assessments": terminal_by_subject,
    }
    return ledger_rows, terminal_payload, delta_rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        default=str(pathlib.Path(__file__).resolve().parents[2]),
        help="Repository root",
    )
    parser.add_argument("--tfqm-rust", default=str(DEFAULT_TFQM_RUST))
    parser.add_argument(
        "--skip-recovery-write",
        action="store_true",
        help="Do not rewrite retired/pr516_recovered blobs",
    )
    args = parser.parse_args()
    repo = pathlib.Path(args.root).resolve()
    tfqm_rust = pathlib.Path(args.tfqm_rust)

    ledger, recovery_entries, recovery_manifest = run_pr516_audit_and_recovery(
        repo, write_recovered=not args.skip_recovery_write
    )
    write_json_lf(
        repo / "governance/rust/reviews/pr516/coverage_ledger.json", ledger
    )
    write_json_lf(
        repo / "governance/rust/manifests/pr516_recovery_manifest.json",
        recovery_manifest,
    )

    hist_rows, terminal_payload, delta_rows = consolidate_tfqm_and_delta_manifest(
        repo, tfqm_rust, recovery_entries
    )
    hist_path = repo / "governance/rust/history/history_ledger.jsonl"
    hist_bytes = (
        "\n".join(json.dumps(r, sort_keys=True) for r in hist_rows) + ("\n" if hist_rows else "")
    ).encode("utf-8")
    write_lf_bytes(hist_path, hist_bytes)
    write_json_lf(
        repo / "governance/rust/history/tfqm_terminal_assessments.json",
        terminal_payload,
    )

    csv_path = repo / "governance/rust/manifests/delta_manifest.csv"
    csv_path.parent.mkdir(parents=True, exist_ok=True)
    with csv_path.open("w", encoding="utf-8", newline="\n") as fh:
        w = csv.DictWriter(
            fh,
            fieldnames=[
                "module_path",
                "current_tier",
                "missing_gates",
                "latest_assessment_hash",
                "binding_status",
                "crate",
            ],
            lineterminator="\n",
        )
        w.writeheader()
        for row in delta_rows:
            w.writerow({k: row[k] for k in w.fieldnames})

    tier_counts = collections.Counter(r["current_tier"] for r in delta_rows)
    bind_counts = collections.Counter(r["binding_status"] for r in delta_rows)
    write_json_lf(
        repo / "governance/rust/manifests/delta_manifest.json",
        {
            "schema_version": "omega.rust-delta-manifest.v1",
            "total_live_rust_sources": len(delta_rows),
            "tier_counts": dict(sorted(tier_counts.items())),
            "binding_counts": dict(sorted(bind_counts.items())),
            "entries": delta_rows,
        },
    )

    print(
        json.dumps(
            {
                "live_rust_sources": len(delta_rows),
                "recovered_pr516_records": len(recovery_entries),
                "history_ledger_rows": len(hist_rows),
                "tfqm_terminal_assessments": terminal_payload["terminal_count"],
                "tier_counts": dict(sorted(tier_counts.items())),
                "binding_counts": dict(sorted(bind_counts.items())),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
