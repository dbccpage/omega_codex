#!/usr/bin/env python3
"""Container entry point: sync a clean checkout of one commit, then plan or run its checks.

  ci_entry.py plan --sha S --base B [--all]            -> writes /out/plan.json
  ci_entry.py run  --sha S --toolchains python,lean    -> runs those plan items, writes /out/results.json

/src  : the Windows repository, mounted read-only (objects are borrowed, never written)
/work : a persistent Docker volume holding the clean checkout plus .lake and cargo caches
/out  : results for the host
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path

SRC, WORK, OUT = Path("/src"), Path("/work/repo"), Path("/out")


def sh(*cmd: str, cwd: Path | None = None) -> None:
    subprocess.run(cmd, cwd=cwd, check=True)


def sync(sha: str) -> None:
    """Exact tree of `sha` with LF line endings; keeps only the build caches between runs."""
    if not (WORK / ".git").is_dir():
        sh("git", "clone", "--quiet", "--shared", "--no-checkout", str(SRC), str(WORK))
    sh("git", "-c", "core.autocrlf=false", "fetch", "--quiet", "--no-tags", str(SRC), sha, cwd=WORK)
    sh("git", "-c", "core.autocrlf=false", "checkout", "--quiet", "--force", "--detach", sha, cwd=WORK)
    sh("git", "clean", "-ffdxq", "-e", ".lake", cwd=WORK)
    # verify_genesis_record needs main's history for the publication anchor.
    subprocess.run(["git", "fetch", "--quiet", "--no-tags", str(SRC), "+refs/remotes/origin/main:refs/remotes/origin/main"],
                   cwd=WORK, check=False)


def plan(args) -> int:
    sync(args.sha)
    files = None if args.all else subprocess.run(
        ["git", "diff", "--name-only", f"{args.base}...{args.sha}"], cwd=WORK, check=True,
        capture_output=True, text=True).stdout.split()
    os.environ["OMEGA_ROOT"] = str(WORK)
    sys.path.insert(0, "/opt/omega-ci")
    import select_checks
    res = select_checks.select(files or [], run_all=args.all)
    res.update(sha=args.sha, base=args.base)
    (OUT / "plan.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    return 0


def run(args) -> int:
    sync(args.sha)
    res = json.loads((OUT / "plan.json").read_text(encoding="utf-8"))
    want = set(args.toolchains.split(","))
    os.environ.setdefault("CARGO_TARGET_DIR", "/work/cargo-target")
    results, failed = [], 0
    for item in res["plan"]:
        if item["toolchain"] not in want:
            continue
        t0 = time.monotonic()
        env = {**os.environ, **item.get("env", {})}
        print(f"\n=== {item['check']}  ({'; '.join(item['why'][:2])})", flush=True)
        try:
            rc = subprocess.run(item["cmd"], cwd=WORK, env=env, timeout=args.timeout).returncode
        except subprocess.TimeoutExpired:
            rc = "TIMEOUT"
        ok = rc == 0
        failed += not ok
        results.append({"check": item["check"], "rc": rc, "ok": ok, "seconds": round(time.monotonic() - t0, 1)})
        print(f"--- {'PASS' if ok else 'FAIL'} {item['check']} rc={rc} {results[-1]['seconds']}s", flush=True)
    name = "results-" + "-".join(sorted(want)) + ".json"
    (OUT / name).write_text(json.dumps({"sha": args.sha, "results": results}, indent=1), encoding="utf-8")
    return 1 if failed else 0


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="mode", required=True)
    p = sub.add_parser("plan"); p.add_argument("--sha", required=True); p.add_argument("--base", default="origin/main")
    p.add_argument("--all", action="store_true")
    r = sub.add_parser("run"); r.add_argument("--sha", required=True); r.add_argument("--toolchains", required=True)
    r.add_argument("--timeout", type=int, default=3600)
    a = ap.parse_args()
    return plan(a) if a.mode == "plan" else run(a)


if __name__ == "__main__":
    sys.exit(main())
