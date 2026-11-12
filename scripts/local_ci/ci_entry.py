#!/usr/bin/env python3
"""Container entry point: sync a clean checkout of one commit, then plan or run its checks.

  ci_entry.py plan --sha S --base B [--all] [--waive GLOB ...]   -> /out/plan.json
  ci_entry.py run  --sha S --toolchains python,lean [--allow-skip CHECK ...]
                                                                -> /out/results-<toolchains>.json

/src  : the repository's *common* git directory, mounted read-only. Linked worktrees work
        because their objects and refs live there, not in the worktree's `.git` pointer file.
/work : one persistent Docker volume with the clean checkout and the .lake / cargo caches.
        Runs are serialized by an exclusive lock on /work/.omega-ci.lock.
/out  : a directory unique to this invocation, created by run.ps1.

Result statuses: PASS, FAIL, TIMEOUT, SKIPPED (exit 0 but tests were skipped, which is not
a pass unless explicitly allowed), NOT_RUN (a prerequisite failed).
"""
from __future__ import annotations

import argparse
import json
import os
import re
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

SRC, WORK, OUT = Path("/src"), Path("/work/repo"), Path("/out")
LOCK = Path("/work/.omega-ci.lock")
STRICT_LEAN_ENV = {"OMEGA_REQUIRE_LEAN_ARTIFACTS": "1"}
SKIP_PATTERNS = (re.compile(r"\bskipped=(\d+)"), re.compile(r"\b(\d+) skipped\b"))


class PlanMismatch(RuntimeError):
    pass


def acquire_lock(path: Path):
    """Exclusive, released by the OS when the process exits (even on a crash)."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fh = open(path, "a+")
    try:
        import fcntl  # noqa: PLC0415
        try:
            fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            fh.close()
            raise RuntimeError(f"another local CI run holds {path}") from exc
    except ImportError:  # Windows (used by the unit tests on the host)
        import msvcrt  # noqa: PLC0415
        try:
            msvcrt.locking(fh.fileno(), msvcrt.LK_NBLCK, 1)
        except OSError as exc:
            fh.close()
            raise RuntimeError(f"another local CI run holds {path}") from exc
    return fh


def sh(*cmd: str, cwd: Path | None = None) -> None:
    subprocess.run(cmd, cwd=cwd, check=True)


def sync(sha: str) -> None:
    """Exact tree of `sha` with LF line endings; keeps only the build caches between runs."""
    if not (WORK / ".git").is_dir():
        sh("git", "clone", "--quiet", "--shared", "--no-checkout", str(SRC), str(WORK))
    sh("git", "-c", "core.autocrlf=false", "fetch", "--quiet", "--no-tags", str(SRC), sha, cwd=WORK)
    sh("git", "-c", "core.autocrlf=false", "checkout", "--quiet", "--force", "--detach", sha, cwd=WORK)
    sh("git", "clean", "-ffdxq", "-e", ".lake", cwd=WORK)
    subprocess.run(["git", "fetch", "--quiet", "--no-tags", str(SRC),
                    "+refs/remotes/origin/main:refs/remotes/origin/main"], cwd=WORK, check=False)
    head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=WORK, capture_output=True, text=True,
                          check=True).stdout.strip()
    if head != sha:
        raise PlanMismatch(f"checkout is at {head}, expected {sha}")


def skipped_count(output: str) -> int:
    return sum(int(m) for pat in SKIP_PATTERNS for m in pat.findall(output))


def classify(rc, output: str, allowed_skip: bool) -> str:
    if rc == "TIMEOUT":
        return "TIMEOUT"
    if rc != 0:
        return "FAIL"
    if skipped_count(output) and not allowed_skip:
        return "SKIPPED"
    return "PASS"


def load_plan(out: Path, sha: str) -> dict:
    res = json.loads((out / "plan.json").read_text(encoding="utf-8"))
    if res.get("sha") != sha:
        raise PlanMismatch(f"plan.json is for {res.get('sha')}, not {sha}; refusing to run it")
    return res


def plan(args) -> int:
    sync(args.sha)
    files = []
    if not args.all:
        sh("git", "fetch", "--quiet", "--no-tags", str(SRC), args.base, cwd=WORK)
        diff = subprocess.run(
            ["git", "diff", "--name-only", "-z", f"{args.base}...{args.sha}"],
            cwd=WORK, check=True, capture_output=True, text=True,
        ).stdout
        files = [path for path in diff.split("\0") if path]
    os.environ["OMEGA_ROOT"] = str(WORK)
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import select_checks  # noqa: PLC0415
    select_checks.ROOT = WORK
    res = select_checks.select(files, run_all=args.all, waive=args.waive)
    res.update(sha=args.sha, base=args.base)
    (OUT / "plan.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    return 0


def run_one(cmd: list[str], env: dict, timeout: int) -> tuple[object, str]:
    """Run, stream output to the console, and keep it for skip detection."""
    lines: list[str] = []
    try:
        with subprocess.Popen(
            cmd, cwd=WORK, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, errors="replace", start_new_session=True,
        ) as proc:
            timed_out = threading.Event()

            def kill() -> None:
                timed_out.set()
                try:
                    if os.name == "posix":
                        os.killpg(proc.pid, signal.SIGKILL)
                    else:
                        proc.kill()
                except ProcessLookupError:
                    pass

            timer = threading.Timer(timeout, kill)
            timer.start()
            try:
                for line in proc.stdout:
                    sys.stdout.write(line)
                    lines.append(line)
                rc = proc.wait()
            finally:
                timer.cancel()
        return ("TIMEOUT" if timed_out.is_set() else rc), "".join(lines)
    except FileNotFoundError as exc:
        return 127, str(exc)


def run(args) -> int:
    res = load_plan(OUT, args.sha)
    sync(args.sha)
    want = set(args.toolchains.split(","))
    os.environ.setdefault("CARGO_TARGET_DIR", "/work/cargo-target")
    results, lake_ok = [], True
    for item in res["plan"]:
        if item["toolchain"] not in want:
            continue
        t0 = time.monotonic()
        print(f"\n=== {item['check']}  ({'; '.join(item['why'][:2])})", flush=True)
        if item["toolchain"] == "lean" and item["kind"] != "lake" and not lake_ok:
            status, rc = "NOT_RUN", None
        else:
            env = {**os.environ, **item.get("env", {})}
            if item["toolchain"] == "lean":
                env.update(STRICT_LEAN_ENV)  # same strictness as the hosted Lean job
            rc, output = run_one(item["cmd"], env, args.timeout)
            status = classify(rc, output, item["check"] in args.allow_skip)
            if item["kind"] == "lake" and status != "PASS":
                lake_ok = False
        results.append({"check": item["check"], "status": status, "rc": rc,
                        "seconds": round(time.monotonic() - t0, 1)})
        print(f"--- {status} {item['check']} rc={rc} {results[-1]['seconds']}s", flush=True)
    name = "results-" + "-".join(sorted(want)) + ".json"
    (OUT / name).write_text(json.dumps({"sha": args.sha, "results": results}, indent=1), encoding="utf-8")
    return 0 if all(r["status"] == "PASS" for r in results) else 1


def main() -> int:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="mode", required=True)
    p = sub.add_parser("plan")
    p.add_argument("--sha", required=True)
    p.add_argument("--base", required=True)
    p.add_argument("--all", action="store_true")
    p.add_argument("--waive", nargs="*", default=[])
    r = sub.add_parser("run")
    r.add_argument("--sha", required=True)
    r.add_argument("--toolchains", required=True)
    r.add_argument("--timeout", type=int, default=3600)
    r.add_argument("--allow-skip", nargs="*", default=[])
    a = ap.parse_args()
    try:
        _lock = acquire_lock(LOCK)
        return plan(a) if a.mode == "plan" else run(a)
    except (RuntimeError, PlanMismatch) as exc:
        print(f"local CI refused: {exc}", file=sys.stderr)
        return 3


if __name__ == "__main__":
    sys.exit(main())
