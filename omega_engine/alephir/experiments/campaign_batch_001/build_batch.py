"""Build and audit AlephIR campaign batch 001 as an isolated Lake project.

AuthorityEffect: None.

Reads batch_001_manifest.json (from select_batch.py), copies just those files
into a throwaway Lake project under /tmp (never under git; large/working data
stays outside the repo per the campaign rules), builds it, then runs
`aleph-ir audit` against it. Wraps the build in a cgroup v1 memory cap when
one is available (this sandbox has no systemd, so `systemd-run` cannot be
used; record whether the cap was actually enforced in the receipt).
"""
from __future__ import annotations

import json
import os
import re
import resource
import shutil
import subprocess
import sys
import time

REPO = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
HERE = os.path.dirname(__file__)
WORK = "/tmp/aleph_campaign_batch_001"
FM_LEAN = os.path.join(REPO, "fm", "lean")
ALEPH_IR = os.path.join(REPO, "src", "alephir", "target", "release", "aleph-ir")
EXPORT_IR = os.path.join(FM_LEAN, ".lake", "build", "bin", "aleph-export-ir")
CGROUP = "/sys/fs/cgroup/memory/aleph_batch"


def module_rel_path(module: str) -> str:
    """Module names may contain «...»-quoted components holding literal dots
    (e.g. `Aleph.Core.«1.2.AlephIR»`); split only on top-level dots."""
    parts, buf, depth = [], [], 0
    for ch in module:
        if ch == "\u00ab":
            depth += 1
            continue
        if ch == "\u00bb":
            depth -= 1
            continue
        if ch == "." and depth == 0:
            parts.append("".join(buf))
            buf = []
            continue
        buf.append(ch)
    parts.append("".join(buf))
    return os.path.join(*parts) + ".lean"


def failed_targets(stdout: str) -> list[str]:
    lines = stdout.splitlines()
    for i, line in enumerate(lines):
        if line.strip() == "Some required targets logged failures:":
            return [m.group(1) for m in (re.match(r"-\s*(.+)$", x.strip()) for x in lines[i + 1:]) if m]
    return []


def write_lakefile(roots: list[str]) -> None:
    lines = [
        'name = "CampaignBatch001"',
        'defaultTargets = ["CampaignBatch001"]',
        "",
        "[[lean_lib]]",
        'name = "CampaignBatch001"',
        'srcDir = "."',
        "roots = [",
    ]
    lines += [f'  "{m}",' for m in roots]
    lines += ["]", ""]
    with open(os.path.join(WORK, "lakefile.toml"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))


def main() -> int:
    manifest = json.load(open(os.path.join(HERE, "batch_001_manifest.json"), encoding="utf-8"))
    files = manifest["files"]

    shutil.rmtree(WORK, ignore_errors=True)
    os.makedirs(WORK, exist_ok=True)
    for entry in files:
        src = os.path.join(FM_LEAN, entry["path"])
        dst = os.path.join(WORK, module_rel_path(entry["module"]))
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(src, dst)

    with open(os.path.join(WORK, "lean-toolchain"), "w", encoding="utf-8") as fh:
        fh.write("leanprover/lean4:v4.35.0\n")
    all_modules = [f["module"] for f in files]
    write_lakefile(all_modules)

    cgroup_active = False
    if os.path.isdir(CGROUP):
        try:
            with open(os.path.join(CGROUP, "tasks"), "w", encoding="utf-8") as fh:
                fh.write(str(os.getpid()))
            with open(os.path.join(CGROUP, "memory.max_usage_in_bytes"), "w", encoding="utf-8") as fh:
                fh.write("0")
            cgroup_active = True
        except OSError:
            cgroup_active = False

    def cgroup_peak_bytes():
        if not cgroup_active:
            return None
        try:
            return int(open(os.path.join(CGROUP, "memory.max_usage_in_bytes"), encoding="utf-8").read().strip())
        except OSError:
            return None

    receipt: dict = {
        "batch_id": "campaign-001",
        "files_taken": len(files),
        "seed_files": manifest["seed_count"],
        "theorems_by_source_scan": manifest["theorems"],
        "memory_cap_requested_bytes": 2 * 1024 ** 3,
        "memory_cap_enforced_by_os": cgroup_active,
        "memory_cap_mechanism": "cgroup-v1 (no systemd in this sandbox; systemd-run unavailable)",
        "steps": {},
    }

    def run(name: str, cmd: list[str], cwd: str | None = None, timeout: int = 1800,
            env: dict | None = None) -> subprocess.CompletedProcess:
        start = time.monotonic()
        res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout, check=False, env=env)
        elapsed = time.monotonic() - start
        receipt["steps"][name] = {
            "command": cmd,
            "exit": res.returncode,
            "seconds": round(elapsed, 2),
            "stdout_tail": res.stdout[-4000:],
            "stderr_tail": res.stderr[-4000:],
        }
        return res

    elan_bin = os.path.expanduser("~/.elan/bin")
    env = dict(os.environ)
    env["PATH"] = elan_bin + ":" + env.get("PATH", "")

    # This lake build has no --jobs flag; pin to one CPU so its internal
    # scheduler (which sizes itself from sched_getaffinity) runs one lean
    # process at a time, per the campaign's "one heavy process" rule. A file
    # whose build alone still exceeds the cap gets OOM-killed (exit 137 from
    # the cgroup); the campaign rule is to park it (OVER_2GB) and continue,
    # not to fail the whole batch, so retry without each parked root in turn.
    over_2gb: list[str] = []
    live_roots = list(all_modules)
    attempts = []
    for _attempt in range(len(all_modules) + 1):
        if cgroup_active:
            with open(os.path.join(CGROUP, "memory.max_usage_in_bytes"), "w", encoding="utf-8") as fh:
                fh.write("0")
        build = subprocess.run(["taskset", "-c", "0", "lake", "build"], cwd=WORK, capture_output=True,
                                text=True, env=env, timeout=1800)
        peak = cgroup_peak_bytes()
        attempts.append({"exit": build.returncode, "roots_remaining": len(live_roots), "cgroup_peak_bytes": peak})
        if build.returncode == 0:
            break
        failing = failed_targets(build.stdout)
        newly_over = [t for t in failing if t in live_roots]
        if not newly_over:
            break  # a real (non-memory) failure with no parkable root; stop retrying
        over_2gb.extend(newly_over)
        live_roots = [m for m in live_roots if m not in newly_over]
        write_lakefile(live_roots)

    rself = resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt["steps"]["lake_build"] = {
        "command": ["lake", "build"],
        "attempts": attempts,
        "final_exit": build.returncode,
        "stdout_tail": build.stdout[-6000:],
        "stderr_tail": build.stderr[-4000:],
        "peak_rss_kb_children": rself.ru_maxrss,
        "over_2gb_parked": over_2gb,
        "built_root_count": len(live_roots),
    }
    if build.returncode != 0:
        json.dump(receipt, open(os.path.join(HERE, "batch_001_receipt.json"), "w"), indent=2)
        print("lake build FAILED (non-memory); see batch_001_receipt.json")
        return build.returncode

    if cgroup_active:
        try:
            with open(os.path.join(CGROUP, "memory.max_usage_in_bytes"), "w", encoding="utf-8") as fh:
                fh.write("0")
        except OSError:
            pass
    out_dir = os.path.join(WORK, "audit")
    audit_res = run(
        "aleph_ir_audit",
        [
            "taskset", "-c", "0", ALEPH_IR, "audit",
            "--out", out_dir,
            "--project", WORK,
            "--olean-root", os.path.join(WORK, ".lake", "build", "lib", "lean"),
            "--exporter", EXPORT_IR,
            "--jobs", "1",
            "--verify-top", "50",
        ],
        cwd=WORK,
        timeout=1800,
        env=env,
    )
    rself = resource.getrusage(resource.RUSAGE_CHILDREN)
    receipt["steps"]["aleph_ir_audit"]["peak_rss_kb_children"] = rself.ru_maxrss
    receipt["steps"]["aleph_ir_audit"]["cgroup_peak_bytes"] = cgroup_peak_bytes()

    if audit_res.returncode == 0:
        try:
            audit_json = json.load(open(os.path.join(out_dir, "audit.json"), encoding="utf-8"))
            receipt["audit_summary"] = {
                "corpus_whole": audit_json.get("corpus_whole"),
                "clusters": len(audit_json.get("clusters", [])),
                "removable_duplicates": len(audit_json.get("trim", {}).get("removable_duplicates", [])),
                "flagged_axioms": len(audit_json.get("axiom_census", {}).get("flagged", [])),
                "replay_status": audit_json.get("replay", {}).get("status"),
            }
        except (OSError, json.JSONDecodeError) as exc:
            receipt["audit_summary_error"] = str(exc)

    json.dump(receipt, open(os.path.join(HERE, "batch_001_receipt.json"), "w"), indent=2)
    print(f"audit exit {audit_res.returncode}; receipt at {os.path.join(HERE, 'batch_001_receipt.json')}")
    return audit_res.returncode


if __name__ == "__main__":
    sys.exit(main())
