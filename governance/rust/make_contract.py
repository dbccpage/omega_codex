#!/usr/bin/env python3
"""Workspace Make-contract runner for Rust contract verification, score audits, and oracles."""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import os
import pathlib
import subprocess
import sys
from typing import Any

try:
    import yaml
except ImportError:  # pragma: no cover
    yaml = None

GATE_ORDER = ("G1", "G2", "G3", "G4", "G5")
GRADE_SET = {"E", "D", "C", "B", "A", "A+"}
L4_PLUS_GRADES = {"D", "C", "B", "A", "A+"}


def _parse_structured_text(raw: str) -> dict[str, Any]:
    lines = raw.splitlines()
    idx = 0
    while idx < len(lines):
        stripped = lines[idx].strip()
        if not stripped or stripped.startswith("#"):
            idx += 1
            continue
        break
    body = "\n".join(lines[idx:]).lstrip()
    if not body:
        return {}
    if body.startswith("{"):
        parsed = json.loads(body)
        return parsed if isinstance(parsed, dict) else {}
    if yaml is not None:
        parsed = yaml.safe_load(raw)
        return parsed if isinstance(parsed, dict) else {}
    return {}


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def discover_active_records(repo: pathlib.Path) -> tuple[dict[str, pathlib.Path], list[str]]:
    """Return mapping source_rel -> record_path, plus any dual-location conflicts."""
    by_source: dict[str, pathlib.Path] = {}
    conflicts: list[str] = []

    records_root = repo / "governance/rust/records"
    if records_root.is_dir():
        for rec in sorted(records_root.rglob("record.contract.score.yaml")):
            rel_src = f"code/rust/{rec.parent.relative_to(records_root).as_posix()}"
            by_source[rel_src] = rec

    rust_root = repo / "code/rust"
    if rust_root.is_dir():
        for rec in sorted(rust_root.rglob("*.contract.score.yaml")):
            try:
                data = json.loads(rec.read_bytes())
                src = data.get("artifact") or ""
            except Exception:
                src = ""
            if not src:
                stem = rec.name[: -len(".contract.score.yaml")]
                parent = rec.parent
                if (parent / stem).is_file():
                    src = (parent / stem).relative_to(repo).as_posix()
                elif (parent / f"{stem}.rs").is_file():
                    src = (parent / f"{stem}.rs").relative_to(repo).as_posix()
                elif (parent / f"{stem}.toml").is_file():
                    src = (parent / f"{stem}.toml").relative_to(repo).as_posix()
                else:
                    src = rec.relative_to(repo).as_posix()
            if src in by_source and by_source[src] != rec:
                conflicts.append(
                    f"conflict for {src}: canonical={by_source[src].relative_to(repo).as_posix()} legacy={rec.relative_to(repo).as_posix()}"
                )
            else:
                by_source.setdefault(src, rec)

    return by_source, conflicts


def _bound_info(doc: dict[str, Any]) -> tuple[str | None, str | None]:
    contract = doc.get("contract") or {}
    art = contract.get("artifact") or {}
    return art.get("path") or contract.get("source_path"), art.get("sha256") or contract.get("source_sha256")


def verify_single_record(
    repo: pathlib.Path, source_rel: str, record_path: pathlib.Path
) -> dict[str, Any]:
    """Validate schema, history integrity, source binding, boundary fixtures, and score."""
    rec_rel = record_path.relative_to(repo).as_posix()
    errors: list[str] = []
    warnings: list[str] = []

    try:
        doc = json.loads(record_path.read_bytes())
    except Exception as exc:
        return {
            "source_path": source_rel,
            "record_path": rec_rel,
            "tier": "PARSE_ERROR",
            "meets_l4d": False,
            "errors": [f"malformed JSON: {exc}"],
            "warnings": [],
        }

    if doc.get("schema_version") != "tfqm.contract-score.v1":
        errors.append(
            f"schema_version expected 'tfqm.contract-score.v1', found {doc.get('schema_version')!r}"
        )

    for hist_key in ("contract_history", "scoring_history"):
        entries = doc.get(hist_key)
        if not isinstance(entries, list) or not entries:
            errors.append(f"{hist_key} missing or empty")
            continue
        for idx, entry in enumerate(entries):
            raw = entry.get("raw_utf8")
            sha = entry.get("sha256")
            if not isinstance(raw, str) or not isinstance(sha, str):
                errors.append(f"{hist_key}[{idx}] missing raw_utf8/sha256")
                continue
            raw_b = raw.encode("utf-8")
            actual_sha = hashlib.sha256(raw_b).hexdigest()
            if actual_sha != sha:
                errors.append(
                    f"{hist_key}[{idx}] sha256 mismatch: recorded={sha[:12]} actual={actual_sha[:12]}"
                )
            if "bytes" in entry and entry["bytes"] != len(raw_b):
                errors.append(
                    f"{hist_key}[{idx}] byte length mismatch: recorded={entry['bytes']} actual={len(raw_b)}"
                )

    bound_path, bound_sha = _bound_info(doc)
    src_file = repo / source_rel
    if not src_file.is_file():
        warnings.append(f"absent subject file: {source_rel}")
    else:
        actual_src_sha = sha256_file(src_file)
        if not bound_sha or bound_sha != actual_src_sha:
            warnings.append(
                f"stale source sha256: bound={str(bound_sha)[:12]} actual={actual_src_sha[:12]}"
            )
    if bound_path and bound_path != source_rel:
        warnings.append(f"contract path mismatch: expected={source_rel} bound={bound_path}")

    # Verify any *_boundaries.json evidence hashes referenced by latest score
    tier = "UNSCORED"
    meets_l4d = False
    sh = doc.get("scoring_history") or []
    if sh:
        try:
            last_score = _parse_structured_text(sh[-1].get("raw_utf8") or "")
        except Exception as exc:
            errors.append(f"latest scoring_history JSON error: {exc}")
            last_score = {}
        if last_score.get("schema_version") not in (None, "2.0.0"):
            errors.append(f"unexpected score schema_version {last_score.get('schema_version')!r}")
        for ev in last_score.get("evidence") or []:
            ep = ev.get("path")
            esha = ev.get("sha256")
            if isinstance(ep, str) and ep.endswith("_boundaries.json") and isinstance(esha, str):
                ep_file = repo / ep
                if ep_file.is_file():
                    actual_ev = sha256_file(ep_file)
                    if actual_ev != esha:
                        warnings.append(
                            f"stale boundary fixture sha256 ({ep}): bound={esha[:12]} actual={actual_ev[:12]}"
                        )
        gates = last_score.get("gates") or {}
        comp = bool(last_score.get("is_complete"))
        lvl = last_score.get("level")
        grd = last_score.get("composite_grade")
        tok = last_score.get("score_token")
        tier = tok if (comp and tok) else f"INCOMPLETE({lvl or 'UNSET'})"
        meets_l4d = bool(comp and lvl in ("L4", "L5") and grd in L4_PLUS_GRADES)

    return {
        "source_path": source_rel,
        "record_path": rec_rel,
        "tier": tier,
        "meets_l4d": meets_l4d,
        "errors": errors,
        "warnings": warnings,
    }


def cmd_verify_scores(repo: pathlib.Path, args: argparse.Namespace) -> int:
    by_source, conflicts = discover_active_records(repo)
    targets = sorted(by_source.items())
    if args.path:
        norm = args.path.replace("\\", "/")
        if norm.startswith("code/rust/") and norm in by_source:
            targets = [(norm, by_source[norm])]
        else:
            targets = [
                (s, r)
                for s, r in targets
                if s == norm or s.endswith("/" + norm) or r.relative_to(repo).as_posix() == norm
            ]
            if not targets:
                print(json.dumps({"status": "ERROR", "reason": f"no record matching {norm}"}))
                return 2

    tier_counts: collections.Counter[str] = collections.Counter()
    err_list: list[str] = list(conflicts)
    warn_list: list[str] = []
    l4d_pass = 0
    for src, rec in targets:
        res = verify_single_record(repo, src, rec)
        tier_counts[res["tier"]] += 1
        if res["meets_l4d"] and not res["warnings"] and not res["errors"]:
            l4d_pass += 1
        for e in res["errors"]:
            err_list.append(f"{res['record_path']}: {e}")
        for w in res["warnings"]:
            warn_list.append(f"{res['record_path']}: {w}")

    ok = len(err_list) == 0 and (not args.strict or len(warn_list) == 0)
    summary = {
        "status": "PASS" if ok else "FAIL",
        "strict": bool(args.strict),
        "checked_records": len(targets),
        "clean_l4d_plus": l4d_pass,
        "conflicts": len(conflicts),
        "schema_or_integrity_errors": len(err_list),
        "stale_binding_or_path_warnings": len(warn_list),
        "tier_counts": dict(sorted(tier_counts.items())),
        "sample_errors": err_list[:10],
        "sample_warnings": warn_list[:10],
    }
    print(json.dumps(summary, indent=2))
    return 0 if ok else 1


def cargo_env(repo: pathlib.Path) -> dict[str, str]:
    env = os.environ.copy()
    env.setdefault("CARGO_TARGET_DIR", str(pathlib.Path(os.environ.get("TEMP", "/tmp")) / "target_pr516_review"))
    env["CARGO_INCREMENTAL"] = "0"
    env["CARGO_PROFILE_DEV_DEBUG"] = "0"
    return env


def run_cmd(cmd: list[str], cwd: pathlib.Path, env: dict[str, str] | None = None) -> int:
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, check=False)
    return proc.returncode


def cmd_check_contracts(repo: pathlib.Path, args: argparse.Namespace) -> int:
    manifest = repo / "code/rust/Cargo.toml"
    env = cargo_env(repo)
    meta_proc = subprocess.run(
        ["cargo", "metadata", "--offline", "--locked", "--format-version", "1", "--manifest-path", str(manifest)],
        cwd=str(repo),
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if meta_proc.returncode != 0:
        print(meta_proc.stderr[:1000], file=sys.stderr)
        return meta_proc.returncode
    meta = json.loads(meta_proc.stdout)
    ws_count = len(meta.get("workspace_members") or [])
    print(json.dumps({"cargo_metadata": "OK", "workspace_members": ws_count}))

    # Fail fast on score/binding errors when strict or filtered by path
    rc = cmd_verify_scores(repo, args)
    if rc != 0:
        return rc

    if args.run_governance_check:
        gcmd = [
            "cargo",
            "run",
            "--offline",
            "--locked",
            "-j",
            "1",
            "--manifest-path",
            str(manifest),
            "-p",
            "governance",
            "--bin",
            "governance-check",
            "--",
            "--root",
            str(repo),
            "check",
        ]
        if args.changed_since:
            gcmd.extend(["--changed-since", args.changed_since])
        return run_cmd(gcmd, repo, env)
    return 0


def cmd_test_oracles(repo: pathlib.Path) -> int:
    manifest = str(repo / "code/rust/Cargo.toml")
    env = cargo_env(repo)
    suites = [
        ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", manifest, "-p", "governance"],
        ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", manifest, "-p", "tfqm_genesis_tm"],
        ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", manifest, "-p", "omega_qed", "--all-targets"],
        ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", manifest, "-p", "omega_mub", "--test", "mub_normalized_triples"],
        ["cargo", "test", "--offline", "--locked", "-j", "1", "--manifest-path", manifest, "-p", "omega_mub", "--lib", "--", "mub6_szollosi_t5_cover"],
    ]
    results = []
    overall = 0
    for cmd in suites:
        rc = run_cmd(cmd, repo, env)
        results.append({"cmd": " ".join(cmd[7:]), "exit_code": rc})
        if rc != 0:
            overall = rc
            break
    print(json.dumps({"oracle_suites": results}, indent=2))
    return overall


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        default=str(pathlib.Path(__file__).resolve().parents[2]),
        help="Repository root",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_check = sub.add_parser("check-contracts")
    p_check.add_argument("--path", default=None)
    p_check.add_argument("--changed-since", default=None)
    p_check.add_argument("--strict", action="store_true")
    p_check.add_argument("--run-governance-check", action="store_true")

    p_verify = sub.add_parser("verify-scores")
    p_verify.add_argument("--path", default=None)
    p_verify.add_argument("--strict", action="store_true")

    sub.add_parser("test-oracles")
    sub.add_parser("delta-manifest")
    sub.add_parser("build-index")

    args = parser.parse_args()
    repo = pathlib.Path(args.root).resolve()

    if args.cmd == "check-contracts":
        return cmd_check_contracts(repo, args)
    if args.cmd == "verify-scores":
        return cmd_verify_scores(repo, args)
    if args.cmd == "test-oracles":
        return cmd_test_oracles(repo)
    if args.cmd == "delta-manifest":
        return run_cmd(
            [sys.executable, str(repo / "governance/rust/consolidate_records.py"), "--root", str(repo), "--skip-recovery-write"],
            repo,
        )
    if args.cmd == "build-index":
        return run_cmd(
            [sys.executable, str(repo / "governance/rust/index_records.py"), "--root", str(repo), "build"],
            repo,
        )
    return 2


if __name__ == "__main__":
    sys.exit(main())
