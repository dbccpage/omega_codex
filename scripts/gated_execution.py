#!/usr/bin/env python3
"""Execution evidence for environment-gated checks (the real-Lean mutation suites).

A test module guarded by `unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1")`
exits 0 when the variable is unset: every test is skipped and the run still looks green. File
presence and a zero exit code therefore say nothing about whether its mutants were compiled.

This module keeps four states apart:
  * the check file is present (`presence`);
  * the check is gated by an environment variable (`gate_env`), so an ungated run skips it;
  * a receipt records one gated run: command, environment, commit, Lean and Python versions,
    tests run, skipped, failures and errors, bound to the SHA-256 of the check, the node's
    Lean source and the node's Lean receipt;
  * the receipt is current and clean (`MUTATION_EXECUTION_VERIFIED`): the bound bytes match,
    at least one test ran, none was skipped, none failed.

The bound bytes are the check, the Lean source and Lean receipt of every owner node, and every
repository Lean source in the transitive import closure of the owner's module (the same closure
`validate_derivation_dag.py` requires of Lean receipts). A change to an imported theorem therefore
makes the receipt stale even when the suite and the node's own module are unchanged.

A receipt is a self-reported attestation: the recorder ran the suite and wrote the counts. The
reader validates it strictly (every field present with its type, owners, command, gate,
toolchain, a 40-hex commit with a clean worktree for the bound files and, where the commit is in
the local history, the bound bytes at that commit) and labels the result
`attestation: SELF_REPORTED_RECEIPT`. Only `replay` re-runs the suite and compares; its result is
labelled `INDEPENDENTLY_REPLAYED` and is not written into the audit.

Usage, to record a receipt (needs `lean` on PATH and `lake build` done):
  python3 scripts/gated_execution.py record tests/test_x_mutations.py
  python3 scripts/gated_execution.py record-all [--jobs 4]
  python3 scripts/gated_execution.py status [--node DER-n]
  python3 scripts/gated_execution.py check     # exit 1 unless every receipt is current
  python3 scripts/gated_execution.py replay tests/test_x_mutations.py   # re-run and compare
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import datetime as _dt
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from validate_derivation_dag import lean_import_closure_files  # noqa: E402
RECEIPT_DIR = "docs/gated_execution_receipts"
RECEIPT_SCHEMA = "omega_codex.gated_execution_receipt/1"

UNGATED = "UNGATED"
NO_RECEIPT = "GATED_NO_RECEIPT"
STALE = "GATED_RECEIPT_STALE"
SKIPPED = "GATED_RECEIPT_SKIPPED"
FAILED = "GATED_RECEIPT_FAILED"
MALFORMED = "GATED_RECEIPT_MALFORMED"
VERIFIED = "MUTATION_EXECUTION_VERIFIED"

SELF_REPORTED = "SELF_REPORTED_RECEIPT"
REPLAYED = "INDEPENDENTLY_REPLAYED"

_HEX40 = re.compile(r"^[0-9a-f]{40}$")
_HEX64 = re.compile(r"^[0-9a-f]{64}$")
# field -> type of a receipt written by build_receipt; a receipt with a missing, extra or
# mistyped field is refused (bool is checked apart from int: True is an int in Python)
RECEIPT_FIELDS: dict[str, type] = {
    "schema": str, "check": str, "nodes": list, "command": list, "environment": dict,
    "commit": str, "worktree_clean_for_bound_files": bool, "lean_version": str,
    "python_version": str, "platform": str, "recorded_at": str, "exit_code": int,
    "tests_run": int, "failures": int, "errors": int, "skipped": int, "result": str,
    "bound_sha256": dict, "scope": str,
}

_GATE = re.compile(
    r"skip(?:Unless|If)\(\s*(?:not\s+)?os\.environ\.get\(\s*[\"'](?P<var>[A-Z0-9_]+)[\"']")
_RAN = re.compile(r"^Ran (\d+) tests? in ", re.MULTILINE)
_COUNTS = re.compile(r"(failures|errors|skipped|expected failures|unexpected successes)=(\d+)")


def _sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def gate_env(check: str, root: Path = ROOT) -> list[str]:
    """Environment variables that a check needs set to run instead of skipping."""
    path = root / check
    if not path.is_file() or path.suffix != ".py":
        return []
    return sorted(set(_GATE.findall(path.read_text(encoding="utf-8", errors="replace"))))


def receipt_path(check: str, root: Path = ROOT) -> Path:
    return root / RECEIPT_DIR / (Path(check).stem + ".json")


def owners(check: str, nodes: list[dict[str, Any]]) -> list[dict[str, Any]]:
    return [n for n in nodes if check in n.get("artifacts", {}).get("python_checks", [])]


def bound_files(check: str, owner_nodes: list[dict[str, Any]], root: Path = ROOT) -> list[str]:
    """The check, the Lean source and Lean receipt of every node that lists it, and every
    repository Lean source in the transitive import closure of each such node's module."""
    files = {check}
    for node in owner_nodes:
        arts = node.get("artifacts", {})
        for key in ("lean_file", "receipt_json"):
            if arts.get(key):
                files.add(arts[key])
        if arts.get("lean_module"):
            files.update(lean_import_closure_files(root, arts["lean_module"]))
    return sorted(files)


def expected_command(check: str) -> list[str]:
    module = Path(check).with_suffix("").as_posix().replace("/", ".")
    return ["python3", "-m", "unittest", "-v", module]


def pinned_lean_version(root: Path = ROOT) -> str:
    """The version number pinned in lean-toolchain (`leanprover/lean4:v4.33.0` -> `4.33.0`)."""
    path = root / "lean-toolchain"
    if not path.is_file():
        return ""
    m = re.search(r"v?(\d+\.\d+\.\d+(?:-[\w.]+)?)\s*$", path.read_text(encoding="utf-8").strip())
    return m.group(1) if m else ""


def parse_unittest_output(text: str) -> dict[str, int]:
    """Counts from the summary unittest prints: `Ran N tests` and `OK (skipped=K)` or `FAILED (...)`."""
    ran = _RAN.findall(text)
    counts = {"tests_run": int(ran[-1]) if ran else 0,
              "failures": 0, "errors": 0, "skipped": 0}
    tail = text[text.rfind("Ran "):] if ran else ""
    for key, value in _COUNTS.findall(tail):
        if key in counts:
            counts[key] = int(value)
    return counts


def _git(root: Path, *args: str) -> str:
    proc = subprocess.run(["git", *args], cwd=root, capture_output=True, text=True, check=False)
    return proc.stdout.strip() if proc.returncode == 0 else ""


def _lean_version() -> str:
    try:
        proc = subprocess.run(["lean", "--version"], capture_output=True, text=True, check=False)
    except FileNotFoundError:
        return ""
    return proc.stdout.strip()


def run_gated(check: str, root: Path = ROOT, *, env_vars: list[str] | None = None,
              timeout: int = 3600) -> tuple[list[str], dict[str, str], subprocess.CompletedProcess]:
    env_vars = gate_env(check, root) if env_vars is None else env_vars
    module = Path(check).with_suffix("").as_posix().replace("/", ".")
    command = [sys.executable, "-m", "unittest", "-v", module]
    gate = {var: "1" for var in env_vars}
    env = {**os.environ, **gate, "PYTHONDONTWRITEBYTECODE": "1"}
    proc = subprocess.run(command, cwd=root, env=env, capture_output=True, text=True,
                          encoding="utf-8", errors="replace", check=False, timeout=timeout)
    return expected_command(check), gate, proc


def build_receipt(check: str, owner_nodes: list[dict[str, Any]], root: Path = ROOT) -> dict[str, Any]:
    env_vars = gate_env(check, root)
    if not env_vars:
        raise ValueError(f"{check} is not gated by an environment variable; nothing to record")
    files = bound_files(check, owner_nodes, root)
    before = {rel: _sha256(root / rel) for rel in files}
    command, gate, proc = run_gated(check, root, env_vars=env_vars)
    after = {rel: _sha256(root / rel) for rel in files}
    if before != after:
        raise ValueError(f"{check}: bound files changed during the run")
    counts = parse_unittest_output(proc.stdout + "\n" + proc.stderr)
    clean = (proc.returncode == 0 and counts["tests_run"] > 0 and counts["skipped"] == 0
             and counts["failures"] == 0 and counts["errors"] == 0)
    return {
        "schema": RECEIPT_SCHEMA,
        "check": check,
        "nodes": sorted(n["id"] for n in owner_nodes),
        "command": command,
        "environment": gate,
        "commit": _git(root, "rev-parse", "HEAD"),
        "worktree_clean_for_bound_files": not _git(root, "status", "--porcelain", "--", *files),
        "lean_version": _lean_version(),
        "python_version": platform.python_version(),
        "platform": platform.platform(),
        "recorded_at": _dt.datetime.now(_dt.timezone.utc).replace(microsecond=0).isoformat(),
        "exit_code": proc.returncode,
        **counts,
        "result": "PASS" if clean else "FAIL",
        "bound_sha256": before,
        "scope": ("One execution of the gated test module with its gate set. It establishes that "
                  "the listed tests ran on the bound bytes; it does not re-run on later bytes."),
    }


def receipt_problems(data: Any, check: str, owner_nodes: list[dict[str, Any]],
                     root: Path = ROOT) -> list[str]:
    """Why a decoded receipt is not a complete attestation of a gated run of `check`.

    Shape: a JSON object with exactly the fields of RECEIPT_FIELDS, each of its type. Content:
    schema and check name, owner set, command, gate environment, the pinned Lean toolchain, a
    Python version, a 40-hex commit with the bound files clean in the worktree, and 64-hex
    digests. Counts and freshness are judged afterwards by classify.
    """
    if not isinstance(data, dict):
        return [f"receipt is a JSON {type(data).__name__}, not an object"]
    problems: list[str] = []
    for field, typ in RECEIPT_FIELDS.items():
        if field not in data:
            problems.append(f"missing field {field}")
            continue
        value = data[field]
        if typ is int and (isinstance(value, bool) or not isinstance(value, int)):
            problems.append(f"{field} is not an integer")
        elif typ is not int and not isinstance(value, typ):
            problems.append(f"{field} is not a {typ.__name__}")
    for field in sorted(set(data) - set(RECEIPT_FIELDS)):
        problems.append(f"unexpected field {field}")
    if problems:
        return problems
    if data["schema"] != RECEIPT_SCHEMA:
        problems.append("schema")
    if data["check"] != check:
        problems.append("check name")
    nodes = data["nodes"]
    if not all(isinstance(x, str) for x in nodes) or len(set(nodes)) != len(nodes) \
            or sorted(nodes) != sorted(n["id"] for n in owner_nodes):
        problems.append("nodes do not match the nodes that list the check")
    if data["command"] != expected_command(check):
        problems.append("command")
    env = data["environment"]
    if not all(isinstance(k, str) and isinstance(v, str) for k, v in env.items()):
        problems.append("environment values are not strings")
    pinned = pinned_lean_version(root)
    if not pinned or not re.search(rf"\bversion {re.escape(pinned)}\b", data["lean_version"]):
        problems.append(f"lean_version does not name the pinned toolchain {pinned or '(none)'}")
    if not re.fullmatch(r"3\.\d+\.\d+\S*", data["python_version"]):
        problems.append("python_version")
    if not data["platform"].strip() or not data["recorded_at"].strip():
        problems.append("platform or recorded_at is empty")
    else:
        try:
            _dt.datetime.fromisoformat(data["recorded_at"])
        except ValueError:
            problems.append("recorded_at is not an ISO time")
    if not _HEX40.fullmatch(data["commit"]):
        problems.append("commit is not a 40-hex revision")
    if data["worktree_clean_for_bound_files"] is not True:
        problems.append("bound files were not clean in the worktree when recorded")
    if data["result"] not in ("PASS", "FAIL"):
        problems.append("result")
    digests = data["bound_sha256"]
    if not all(isinstance(k, str) and isinstance(v, str) and _HEX64.fullmatch(v)
               for k, v in digests.items()):
        problems.append("bound_sha256 entries are not 64-hex digests")
    return problems


def commit_binding(data: dict[str, Any], root: Path = ROOT) -> str:
    """MATCH when the recorded commit holds the recorded bytes, MISMATCH when it does not,
    UNAVAILABLE when the commit is not in the local history (a shallow clone)."""
    commit = data["commit"]
    if _git(root, "cat-file", "-t", commit) != "commit":
        return "UNAVAILABLE"
    for rel, digest in data["bound_sha256"].items():
        proc = subprocess.run(["git", "show", f"{commit}:{rel}"], cwd=root, capture_output=True,
                              check=False)
        if proc.returncode != 0 or hashlib.sha256(proc.stdout).hexdigest() != digest:
            return "MISMATCH"
    return "MATCH"


def classify(check: str, owner_nodes: list[dict[str, Any]], root: Path = ROOT) -> dict[str, Any]:
    """Execution state of one check of a node, read from disk only (nothing is executed)."""
    env_vars = gate_env(check, root)
    rec: dict[str, Any] = {"check": check, "gate_env": env_vars}
    if not env_vars:
        rec["status"] = UNGATED
        return rec
    path = receipt_path(check, root)
    rel = path.relative_to(root).as_posix()
    if not path.is_file():
        rec["status"] = NO_RECEIPT
        return rec
    rec["receipt"] = rel
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (ValueError, UnicodeDecodeError):
        rec.update(status=MALFORMED, problems=["not valid JSON"])
        return rec
    problems = receipt_problems(data, check, owner_nodes, root)
    if problems:
        rec.update(status=MALFORMED, problems=problems)
        return rec
    if data["environment"] != {var: "1" for var in env_vars}:
        rec["status"] = SKIPPED
        return rec
    expected = set(bound_files(check, owner_nodes, root))
    recorded = data["bound_sha256"]
    if set(recorded) != expected or any(
            not (root / f).is_file() or _sha256(root / f) != recorded[f] for f in expected):
        rec["status"] = STALE
        return rec
    binding = commit_binding(data, root)
    if binding == "MISMATCH":
        rec.update(status=MALFORMED, problems=["bound bytes differ at the recorded commit"])
        return rec
    rec.update({k: data[k] for k in ("commit", "tests_run", "skipped", "failures", "errors")})
    rec["commit_binding"] = binding
    if data["tests_run"] <= 0 or data["skipped"] != 0:
        rec["status"] = SKIPPED
    elif data["failures"] != 0 or data["errors"] != 0 or data["exit_code"] != 0 \
            or data["result"] != "PASS":
        rec["status"] = FAILED
    else:
        rec["status"] = VERIFIED
        rec["attestation"] = SELF_REPORTED
    return rec


def replay(check: str, root: Path = ROOT) -> dict[str, Any]:
    """Re-run a gated suite now and compare with its receipt (independent of the recorder)."""
    nodes = _nodes(root)
    owner_nodes = owners(check, nodes)
    state = classify(check, owner_nodes, root)
    fresh = build_receipt(check, owner_nodes, root)
    agrees = (state["status"] == VERIFIED and fresh["result"] == "PASS"
              and fresh["tests_run"] == state["tests_run"] and fresh["skipped"] == 0)
    return {"check": check, "receipt_status": state["status"], "replay_result": fresh["result"],
            "replay_tests_run": fresh["tests_run"], "replay_skipped": fresh["skipped"],
            "attestation": REPLAYED if agrees else None, "agrees": agrees}


def node_gated_execution(node: dict[str, Any], nodes: list[dict[str, Any]],
                         root: Path = ROOT) -> tuple[str, list[dict[str, Any]]]:
    """(summary, records) for the gated checks of a node: NONE, VERIFIED or UNVERIFIED."""
    records = [classify(c, owners(c, nodes), root)
               for c in node.get("artifacts", {}).get("python_checks", [])]
    gated = [r for r in records if r["status"] != UNGATED]
    if not gated:
        return "NONE", []
    return ("VERIFIED" if all(r["status"] == VERIFIED for r in gated) else "UNVERIFIED"), gated


def _nodes(root: Path) -> list[dict[str, Any]]:
    return json.loads((root / "dag/derivation_dag.json").read_text(encoding="utf-8"))["nodes"]


def record(check: str, root: Path = ROOT) -> dict[str, Any]:
    receipt = build_receipt(check, owners(check, _nodes(root)), root)
    path = receipt_path(check, root)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="cmd", required=True)
    p_rec = sub.add_parser("record")
    p_rec.add_argument("check")
    p_all = sub.add_parser("record-all")
    p_all.add_argument("--jobs", type=int, default=4)
    p_all.add_argument("--only-missing", action="store_true")
    p_st = sub.add_parser("status")
    p_st.add_argument("--node")
    sub.add_parser("check", help="exit 1 unless every gated check has a current, clean receipt")
    p_rep = sub.add_parser("replay", help="re-run one gated suite and compare with its receipt")
    p_rep.add_argument("check")
    args = parser.parse_args(argv)

    if args.cmd == "record":
        r = record(args.check, ROOT)
        print(json.dumps({k: r[k] for k in ("check", "result", "tests_run", "skipped", "failures", "errors")}))
        return 0 if r["result"] == "PASS" else 1

    if args.cmd == "replay":
        r = replay(args.check, ROOT)
        print(json.dumps(r))
        return 0 if r["agrees"] else 1

    nodes = _nodes(ROOT)
    if args.cmd == "status":
        for n in nodes:
            if args.node and n["id"] != args.node:
                continue
            summary, recs = node_gated_execution(n, nodes, ROOT)
            for r in recs:
                print(f"{n['id']}\t{summary}\t{r['status']}\t{r['check']}")
        return 0

    if args.cmd == "check":
        bad_checks = sorted({r["check"] for n in nodes for r in node_gated_execution(n, nodes, ROOT)[1]
                             if r["status"] != VERIFIED})
        for check in bad_checks:
            print(f"{classify(check, owners(check, nodes), ROOT)['status']}\t{check}")
        print(f"{len(bad_checks)} gated check(s) without a current, clean receipt")
        return 1 if bad_checks else 0

    checks = sorted({c for n in nodes for c in n.get("artifacts", {}).get("python_checks", [])
                     if gate_env(c, ROOT)})
    if args.only_missing:
        checks = [c for c in checks
                  if classify(c, owners(c, nodes), ROOT)["status"] != VERIFIED]

    def one(check: str) -> tuple[str, str]:
        try:
            return check, record(check, ROOT)["result"]
        except Exception as exc:  # report and continue with the others
            return check, f"ERROR {exc}"

    bad = 0
    with ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
        for check, result in pool.map(one, checks):
            print(f"{result}\t{check}", flush=True)
            bad += result != "PASS"
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
