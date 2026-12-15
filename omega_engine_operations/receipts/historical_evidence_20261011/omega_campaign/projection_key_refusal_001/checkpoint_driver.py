"""Clean Windows projection/key-refusal checkpoint; retain all failing gates.
AuthorityEffect: None. A red governance corpus is not campaign acceptance.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import sys
from omega_engine_operations.use_cases.verification.windows_campaign_preflight import (
    Recorder, PreflightError, digest, git, utc_now,
)
from omega_engine_operations.use_cases.verification.windows_contract_dispatch_probe import test_result

parser = argparse.ArgumentParser()
parser.add_argument("--root", type=Path, required=True)
parser.add_argument("--source", required=True)
parser.add_argument("--output", type=Path, required=True)
parser.add_argument("--target", type=Path, required=True)
args = parser.parse_args()
root, out, target = args.root.resolve(), args.output.resolve(), args.target.resolve()
if platform.system() != "Windows" or not (root / ".git").is_file():
    raise PreflightError("OWNED_WINDOWS_LINKED_WORKTREE_REQUIRED")
if git(root, "status", "--porcelain=v1", "--untracked-files=all"):
    raise PreflightError("CLEAN_WORKTREE_REQUIRED")
if git(root, "rev-parse", "HEAD").decode().strip() != args.source:
    raise PreflightError("EXACT_SOURCE_REQUIRED")
if out.exists() or out.is_relative_to(root) or target.is_relative_to(root):
    raise PreflightError("NEW_EXTERNAL_OUTPUT_REQUIRED")
out.mkdir(parents=True)
env = dict(os.environ, RUSTUP_TOOLCHAIN="stable-x86_64-pc-windows-msvc",
           CARGO_PROFILE_DEV_DEBUG="0", CARGO_PROFILE_TEST_DEBUG="0",
           CARGO_TARGET_DIR=str(target), PYTHONDONTWRITEBYTECODE="1")
recorder = Recorder(out, env)
workspace = root / "omega_engine/crates_rs"
receipt = {
    "schema_version": "omega.windows-projection-key-checkpoint.v1",
    "authority_effect": "None", "source_commit": args.source,
    "source_tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
    "tracked_dirty": False, "untracked_paths": [], "status": "FAILED",
    "host": platform.platform(), "python": sys.version, "python_executable": sys.executable,
    "runner_sha256": digest(Path(__file__).read_bytes()),
    "lockfiles": {"omega_engine/crates_rs/Cargo.lock": digest((workspace / "Cargo.lock").read_bytes())},
    "commands": recorder.records, "started_utc": utc_now(),
    "build_environment": {key: env[key] for key in ("RUSTUP_TOOLCHAIN", "CARGO_TARGET_DIR",
                        "CARGO_PROFILE_DEV_DEBUG", "CARGO_PROFILE_TEST_DEBUG")},
    "nonclaims": ["full governance", "all-file contract review", "cryptographic protocol soundness",
                  "M1 completion", "Linux portability", "live providers", "release or merge authority"],
}
try:
    receipt["rustc"] = recorder.run("rustc-version", ["rustc", "-vV"], workspace).decode()
    receipt["cargo"] = recorder.run("cargo-version", ["cargo", "--version"], workspace).decode()
    raw = recorder.run("contract-core", ["cargo", "test", "--offline", "--locked", "-j", "1",
                                        "-p", "omega_contract_core", "--lib"], workspace)
    receipt["core_tests"] = test_result(raw, (out / "contract-core.stderr.log").read_bytes(), 0)
    try:
        recorder.run("contracts-all", ["cargo", "test", "--offline", "--locked", "-j", "1",
                                      "-p", "omega_contracts", "--no-fail-fast"], workspace)
    except PreflightError:
        if recorder.records[-1]["exit_code"] != 101 or recorder.records[-1]["failure"]:
            raise
    stdout = (out / "contracts-all.stdout.log").read_text(encoding="utf-8")
    stderr = (out / "contracts-all.stderr.log").read_text(encoding="utf-8")
    if "could not compile" in stderr:
        raise PreflightError("CONTRACTS_TEST_SETUP_FAILURE")
    summaries = re.findall(r"test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;", stdout)
    if not summaries:
        raise PreflightError("MISSING_CONTRACT_TEST_POPULATIONS")
    receipt["contracts_test_summaries"] = [
        dict(zip(("status", "passed", "failed", "ignored", "measured", "filtered"),
                 [state, *map(int, values)])) for state, *values in summaries
    ]
    receipt["failing_tests"] = re.findall(r"^test (\S+) \.\.\. FAILED$", stdout, re.M)
    receipt["zero_test_population_count"] = sum(int(row[1]) + int(row[2]) == 0 for row in summaries)
    try:
        recorder.run("contracts-clippy", ["cargo", "clippy", "--offline", "--locked", "-j", "1",
                                         "-p", "omega_contracts", "--all-targets", "--", "-D", "warnings"], workspace)
        receipt["clippy"] = "PASS"
    except PreflightError:
        receipt["clippy"] = "FAIL"
    binaries = {}
    for name in ("contract-core", "contracts-all"):
        stderr = (out / (name + ".stderr.log")).read_text(encoding="utf-8")
        for path in re.findall(r"\(([^()\r\n]+\.exe)\)", stderr):
            binaries[path] = digest(Path(path).read_bytes())
    if not binaries:
        raise PreflightError("MISSING_EXECUTED_BINARY_IDENTITIES")
    receipt["executed_test_binaries"] = binaries
    if git(root, "status", "--porcelain=v1", "--untracked-files=all"):
        raise PreflightError("SOURCE_CHANGED_DURING_VERIFICATION")
    if git(root, "rev-parse", "HEAD").decode().strip() != args.source:
        raise PreflightError("SOURCE_CHANGED_DURING_VERIFICATION")
    receipt["status"] = "CHECKPOINT_EXECUTED_WITH_OPEN_GATES"
except (PreflightError, ValueError, OSError) as error:
    receipt["error"] = str(error)
finally:
    receipt["finished_utc"] = utc_now()
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
print(json.dumps({"status": receipt["status"], "clippy": receipt.get("clippy"),
                  "failing_tests": receipt.get("failing_tests"), "error": receipt.get("error")}), flush=True)
raise SystemExit(0 if receipt["status"] == "CHECKPOINT_EXECUTED_WITH_OPEN_GATES" else 1)
