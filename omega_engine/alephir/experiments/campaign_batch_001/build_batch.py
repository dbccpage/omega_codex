"""Build, audit and replay a recorded AlephIR campaign batch under a checked cap.

AuthorityEffect: None.

Modules are built one at a time in dependency order, inside a Linux memory
cgroup whose limit is read back before anything runs (no cgroup, no run). The
cap's size syntax and environment variable are AlephIR's own
(``aleph_ir.infrastructure.memory_cap``), which does not bound a child tree by
itself. The Lake project stays under /tmp and is reused between runs.
New receipts and evidence go into a fresh directory for each run. Pass
`--output-dir` to keep the run directories in a persistent location.

Exit: 0 every candidate was replayed; 2 usage; 3 no enforceable cap;
4 verification incomplete; 5 replay unavailable.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
sys.path.insert(0, str(REPO / "omega_engine" / "alephir"))
from aleph_ir.infrastructure import memory_cap  # noqa: E402

FM_LEAN = REPO / "fm" / "lean"
ALEPH_IR = REPO / "src" / "alephir" / "target" / "release" / "aleph-ir"
EXPORT_IR = FM_LEAN / ".lake" / "build" / "bin" / "aleph-export-ir"
MODULE_TIMEOUT_S = 900
COMPILE_ERROR_RE = re.compile(r"^error: \S.*\.lean:\d+:\d+", re.MULTILINE)
CORE = {"Init", "Std", "Lean", "Lake"}


class CapUnavailable(RuntimeError):
    pass


class Cgroup:
    """One memory cgroup (v2 or v1) holding every build and audit process."""

    def __init__(self, name: str, cap: int) -> None:
        v2 = Path("/sys/fs/cgroup/cgroup.controllers").is_file()
        self.path = Path("/sys/fs/cgroup" if v2 else "/sys/fs/cgroup/memory") / name
        self.limit_file, self.peak_file, self.events_file = (
            ("memory.max", "memory.peak", "memory.events") if v2 else
            ("memory.limit_in_bytes", "memory.max_usage_in_bytes", "memory.oom_control"))
        try:
            self.path.mkdir(exist_ok=True)
            (self.path / self.limit_file).write_text(str(cap))
            self.limit = int((self.path / self.limit_file).read_text())
            member = subprocess.run(["cat", "/proc/self/cgroup"], preexec_fn=self.join,
                                    capture_output=True, text=True, check=True).stdout
            self.oom_kills()
        except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
            raise CapUnavailable(f"{self.path}: {exc}") from exc
        if self.limit > cap or f"/{name}" not in member:
            raise CapUnavailable(f"effective limit {self.limit}, membership {member!r}")

    def join(self) -> None:
        (self.path / "cgroup.procs").write_text("0")

    def oom_kills(self) -> int:
        pairs = (line.split() for line in (self.path / self.events_file).read_text().splitlines())
        return int(dict(pairs)["oom_kill"])

    def reset_peak(self) -> None:
        try:
            (self.path / self.peak_file).write_text("0")
        except OSError:
            pass  # v2 memory.peak is not resettable on older kernels

    def peak(self) -> int | None:
        try:
            return int((self.path / self.peak_file).read_text())
        except (OSError, ValueError):
            return None


def classify(returncode: int | None, output: str, oom_kills: int) -> str:
    """``returncode`` None means the time limit ran out. OVER_2GB needs the
    kernel's own kill count to rise; an exit code or a failed target is not enough."""
    if returncode is None:
        return "TIMEOUT"
    if returncode == 0:
        return "BUILT"
    if oom_kills > 0:
        return "OVER_2GB"
    if COMPILE_ERROR_RE.search(output):
        return "COMPILE_ERROR"
    return "UNKNOWN"


def run_group(cmd: list[str], timeout: int, **popen) -> tuple[int | None, str]:
    """Run ``cmd``; on timeout kill its whole process group, not just ``cmd``."""
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            text=True, start_new_session=True, **popen)
    try:
        out = proc.communicate(timeout=timeout)[0]
        return proc.returncode, out
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        return None, proc.communicate()[0]


def build_order(files: list[dict]) -> list[dict]:
    by_name = {f["module"]: f for f in files}
    seen, order = set(), []

    def visit(name: str) -> None:
        if name in seen or name not in by_name:
            return
        seen.add(name)
        for imp in by_name[name]["imports"]:
            visit(imp)
        order.append(by_name[name])

    for name in sorted(by_name):
        visit(name)
    return order


def build_modules(files: list[dict], run_one) -> dict:
    """``run_one(module) -> (returncode, output, oom_kills, peak)``."""
    results: dict[str, dict] = {}
    for entry in build_order(files):
        blockers = [imp for imp in entry["imports"] if imp.split(".")[0] not in CORE
                    and results.get(imp, {}).get("status") != "BUILT"]
        if blockers:
            results[entry["module"]] = {"status": "BLOCKED_DEPENDENCY", "blocked_by": blockers}
            continue
        returncode, output, oom, peak = run_one(entry["module"])
        status = classify(returncode, output, oom)
        results[entry["module"]] = {"status": status, "exit": returncode, "oom_kills": oom,
                                    "cgroup_peak_bytes": peak}
        if status != "BUILT":
            results[entry["module"]]["output_tail"] = output[-2000:]
    return results


def module_rel_path(module: str) -> str:
    """Split on dots outside «...»."""
    parts = re.findall(r"«([^»]*)»|([^.«»]+)", module)
    return os.path.join(*[quoted or plain for quoted, plain in parts]) + ".lean"


def prepare_project(files: list[dict], work: Path) -> dict[str, str]:
    """Copy sources (only when changed, so Lake can reuse artifacts); return hashes."""
    hashes = {}
    for entry in files:
        data = (FM_LEAN / entry["path"]).read_bytes()
        hashes[entry["path"]] = hashlib.sha256(data).hexdigest()
        target = work / module_rel_path(entry["module"])
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.is_file() or target.read_bytes() != data:
            target.write_bytes(data)
    (work / "lean-toolchain").write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
    roots = "".join(f'  "{f["module"]}",\n' for f in files)
    (work / "lakefile.toml").write_text(
        'name = "CampaignBatch"\ndefaultTargets = ["CampaignBatch"]\n\n[[lean_lib]]\n'
        f'name = "CampaignBatch"\nsrcDir = "."\nroots = [\n{roots}]\n', encoding="utf-8")
    return hashes


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def keep(source: Path, target: Path) -> dict:
    data = source.read_bytes()
    target.write_bytes(gzip.compress(data, mtime=0))
    return {"file": target.name, "sha256_uncompressed": hashlib.sha256(data).hexdigest()}


def verification(candidates: list[dict], rows: list[dict]) -> dict:
    """Account for every candidate. A row counts as checked only if Lean saw it."""
    by_id = {r.get("request_id"): r for r in rows}
    outcomes, unchecked = [], []
    for c in candidates:
        row = by_id.get(c["request_id"])
        checked = bool(row) and not row.get("invalid_candidate") and any(
            a.get("status") != "not-generated" for a in row.get("attempts") or [])
        outcomes.append({"request_id": c["request_id"], "left": c["left"], "right": c["right"],
                         "class": row["class"] if row else "no-row", "checked": checked,
                         "edge_promoted": bool(row and row.get("edge_promoted"))})
        if not checked:
            unchecked.append(c["request_id"])
    classes: dict[str, int] = {}
    for o in outcomes:
        classes[o["class"]] = classes.get(o["class"], 0) + 1
    return {"status": "complete" if candidates and not unchecked else "incomplete",
            "candidates": len(candidates), "checked": len(candidates) - len(unchecked),
            "promoted": sum(o["edge_promoted"] for o in outcomes), "classes": classes,
            "outcomes": outcomes}


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("batch_id")
    parser.add_argument("--output-dir", type=Path,
                        help="parent directory for the new receipt and evidence")
    args = parser.parse_args(argv)
    batch_id = args.batch_id
    manifest_path = HERE / f"batch_{batch_id}_manifest.json"
    files = json.loads(manifest_path.read_text(encoding="utf-8"))["files"]
    cap = memory_cap.parse_size(os.environ.get(memory_cap.ENV_VAR) or "2G")
    if cap is None or cap > memory_cap.DEFAULT_MAX_MEMORY_BYTES:
        print("the campaign cap is at most 2G")
        return 2
    try:
        group = Cgroup("aleph_campaign", cap)
    except CapUnavailable as exc:
        print(f"refused: no enforceable memory cap ({exc})")
        return 3

    work = Path(f"/tmp/aleph_campaign_batch_{batch_id}")
    hashes = prepare_project(files, work)
    env = dict(os.environ, PATH=os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"])
    env[memory_cap.ENV_VAR] = f"{cap >> 10}K"

    def capped(cmd: list[str], timeout: int):
        before = group.oom_kills()
        group.reset_peak()
        code, out = run_group(cmd, timeout, cwd=work, env=env, preexec_fn=group.join)
        return code, out, group.oom_kills() - before, group.peak()

    modules = build_modules(files, lambda m: capped(["lake", "build", "+" + m], MODULE_TIMEOUT_S))
    built = sum(r["status"] == "BUILT" for r in modules.values())

    # Keep every new receipt and its evidence together outside the repository.
    # Building a recorded batch again must preserve its checked-in artifacts.
    output_dir = args.output_dir.resolve() if args.output_dir is not None else work
    output_dir.mkdir(parents=True, exist_ok=True)
    run_dir = Path(tempfile.mkdtemp(prefix=f"batch-{batch_id}-", dir=output_dir))
    out_dir = run_dir / "audit"
    code, output, oom, peak = capped(
        [str(ALEPH_IR), "audit", "--out", str(out_dir), "--project", str(work),
         "--olean-root", str(work / ".lake" / "build" / "lib" / "lean"),
         "--exporter", str(EXPORT_IR), "--jobs", "1", "--verify-top", os.environ.get("ALEPH_VERIFY_TOP", "50")], 3600)

    receipt = {
        "batch_id": batch_id,
        "kind": "repair-run",
        "memory_cap": {"limit_bytes": group.limit, "cgroup": str(group.path)},
        "build": {"status": "complete" if built == len(files) else "partial" if built else "failed",
                  "built": built, "files": len(files), "modules": modules},
        "export": {"status": "failed", "exit": code, "oom_kills": oom, "cgroup_peak_bytes": peak},
        "replay": {"status": "not-run"},
        "verification": {"status": "incomplete"},
        "binding": {
            "git_head": subprocess.run(["git", "rev-parse", "HEAD"], cwd=REPO, check=True,
                                       capture_output=True, text=True).stdout.strip(),
            "manifest_sha256": sha256(manifest_path),
            "source_sha256": hashes,
            "lean_version": subprocess.run(["lean", "--version"], cwd=work, env=env, check=True,
                                           capture_output=True, text=True).stdout.strip(),
            "sha256": {str(p.relative_to(REPO)): sha256(p) for p in [
                Path(__file__).resolve(), ALEPH_IR, EXPORT_IR,
                *(REPO / "omega_engine/alephir/aleph_ir/infrastructure" / n for n in
                  ("verify_common.py", "verify_replay.py", "verify_names.py"))]},
        },
    }

    audit_path = out_dir / "audit.json"
    if code == 0 and audit_path.is_file():
        audit = json.loads(audit_path.read_text(encoding="utf-8"))
        evidence = run_dir / "evidence"
        evidence.mkdir()
        receipt["export"].update(status="ran", declarations=audit.get("declarations"),
                                 clusters_total=audit.get("clusters_total"),
                                 corpus_whole=audit.get("corpus_whole"))
        receipt["evidence"] = [keep(audit_path, evidence / "audit.json.gz")]
        replay = str(audit.get("replay", {}).get("status", ""))
        receipt["replay"] = {"status": "ran" if replay == "ran" else "unavailable", "detail": replay[-2000:]}
        candidates_path = out_dir / "replay" / "candidates.json"
        rows_path = out_dir / "replay" / "rows.json"
        trial = out_dir / "replay" / "lean" / "Trial.lean"
        if replay != "ran" and candidates_path.is_file() and trial.is_file():
            # The engine holds about 1 GB while its verifier runs, so the two
            # together can pass the cap. Replay the same candidates with the
            # same imports, without the engine resident. The engine's request
            # binding is not applied to rows produced this way.
            imports = [line.split(" ", 1)[1] for line in trial.read_text(encoding="utf-8").splitlines()
                       if line.startswith("import ")]
            rows_path = out_dir / "standalone" / "rows.json"
            rows_path.parent.mkdir()
            cmd = [sys.executable, "-m", "aleph_ir.entrypoints.verify_replay_cli", str(candidates_path),
                   "--workdir", str(rows_path.parent), "--out", str(rows_path),
                   "--lean", os.path.expanduser("~/.elan/bin/lean"),
                   "--lean-path", str(work / ".lake" / "build" / "lib" / "lean")]
            cmd += [arg for module in imports for arg in ("--import", module)]
            env["PYTHONPATH"] = str(REPO / "omega_engine" / "alephir")
            code, output, oom, peak = capped(cmd, 3600)
            receipt["replay"] = {"status": "ran" if code == 0 else "unavailable", "mode": "standalone",
                                 "exit": code, "oom_kills": oom, "cgroup_peak_bytes": peak,
                                 "imports": imports, "engine_attempt": replay[-600:]}
            if code != 0:
                receipt["replay"]["output_tail"] = output[-2000:]
        if receipt["replay"]["status"] == "ran" and rows_path.is_file():
            receipt["evidence"] += [keep(candidates_path, evidence / "candidates.json.gz"),
                                    keep(rows_path, evidence / "rows.json.gz")]
            receipt["verification"] = verification(
                json.loads(candidates_path.read_text(encoding="utf-8")),
                json.loads(rows_path.read_text(encoding="utf-8")))
    else:
        receipt["export"]["output_tail"] = output[-2000:]

    receipt_path = run_dir / f"batch_{batch_id}_repair_receipt.json"
    receipt_path.write_text(
        json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    summary = {k: receipt["build"][k] for k in ("status", "built", "files")}
    print(json.dumps({"receipt": str(receipt_path),
                      "build": summary, "export": receipt["export"]["status"],
                      "replay": receipt["replay"]["status"],
                      "verification": {k: v for k, v in receipt["verification"].items() if k != "outcomes"},
                      "not_built": {m: r["status"] for m, r in modules.items() if r["status"] != "BUILT"}},
                     indent=2, ensure_ascii=False))
    if receipt["replay"]["status"] != "ran":
        return 5
    return 0 if receipt["verification"]["status"] == "complete" else 4


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
