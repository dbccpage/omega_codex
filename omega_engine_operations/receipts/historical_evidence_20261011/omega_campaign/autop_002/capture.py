"""Capture one AutoP command without upgrading diagnostics into authority."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from datetime import datetime, timezone


def git(root: Path, *args: str) -> str:
    result = subprocess.run(["git", *args], cwd=root, capture_output=True, check=True)
    return result.stdout.decode("utf-8").strip()


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--name", required=True)
    parser.add_argument("--cwd", type=Path)
    parser.add_argument("--timeout", type=int, default=600)
    parser.add_argument("argv", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    argv = args.argv[1:] if args.argv[:1] == ["--"] else args.argv
    if not argv or not args.name.replace("-", "").replace("_", "").isalnum():
        parser.error("a simple unique name and producer command are required")
    root, output = args.root.resolve(), args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    receipt_path = output / f"{args.name}.receipt.json"
    if any((output / f"{args.name}.{suffix}").exists() for suffix in (
        "receipt.json", "stdout.log", "stderr.log"
    )):
        parser.error("preserve existing evidence; use a new command name")
    receipt = {
        "schema": "omega.autop.command-observation.v1",
        "authority_effect": "None",
        "source_commit": git(root, "rev-parse", "HEAD"),
        "source_tree": git(root, "rev-parse", "HEAD^{tree}"),
        "status_before": git(root, "status", "--porcelain=v1"),
        "host": platform.platform(), "python": sys.version,
        "python_executable": sys.executable,
        "runner_sha256": sha(Path(__file__).read_bytes()),
        "name": args.name, "argv": argv, "cwd": str(args.cwd or root),
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "rustup_toolchain": os.environ.get("RUSTUP_TOOLCHAIN"),
        "lockfiles": {
            path: sha((root / path).read_bytes())
            for path in ("uv.lock", "omega_engine/crates_rs/Cargo.lock")
            if (root / path).is_file()
        },
        "nonclaims": ["campaign completion", "native execution", "live providers",
                      "Linux portability", "policy or licensing authority"],
    }
    print(f"RUN {args.name}", flush=True)
    try:
        result = subprocess.run(argv, cwd=args.cwd or root, capture_output=True,
                                timeout=args.timeout, check=False)
        stdout, stderr, code = result.stdout, result.stderr, result.returncode
        receipt["failure"] = None
    except subprocess.TimeoutExpired as error:
        stdout, stderr, code = error.stdout or b"", error.stderr or b"", 124
        receipt["failure"] = "TIMEOUT"
    except OSError as error:
        stdout, stderr, code = b"", str(error).encode("utf-8"), 125
        receipt["failure"] = "PRODUCER_UNAVAILABLE"
    for label, data in (("stdout", stdout), ("stderr", stderr)):
        (output / f"{args.name}.{label}.log").write_bytes(data)
        receipt[f"{label}_sha256"] = sha(data)
    receipt.update(exit_code=code,
                   finished_utc=datetime.now(timezone.utc).isoformat(),
                   source_commit_after=git(root, "rev-parse", "HEAD"),
                   status_after=git(root, "status", "--porcelain=v1"))
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n",
                            encoding="utf-8", newline="\n")
    print(stdout.decode("utf-8", errors="replace"), end="", flush=True)
    print(stderr.decode("utf-8", errors="replace"), end="", file=sys.stderr, flush=True)
    print(f"EXIT {args.name}: {code}; receipt={receipt_path}", flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
