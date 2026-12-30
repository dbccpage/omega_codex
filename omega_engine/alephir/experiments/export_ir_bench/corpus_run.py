"""Export every built project `.olean` under a Lake build dir with the native
`aleph-export-ir` and summarise by kind and failure reason (Phase 02 corpus
validation).  AuthorityEffect: None.

    python3 corpus_run.py fm/lean/.lake/build/lib/lean OUT.json [--batch 25] [--proofs]
"""
from __future__ import annotations

import argparse
import collections
import json
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from aleph_ir.domain.export_ir_v2 import check_record_schema  # noqa: E402
from aleph_ir.domain.export_paths import module_from_olean_path  # noqa: E402
from aleph_ir.domain.export_receipt import parse_export_receipts  # noqa: E402
from aleph_ir.infrastructure.export_ir_exe import exporter_command, provenance_problems  # noqa: E402


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("lib_root", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--batch", type=int, default=25)
    ap.add_argument("--proofs", action="store_true")
    a = ap.parse_args()
    sys.setrecursionlimit(100000)
    root = a.lib_root.resolve()
    pairs = sorted((module_from_olean_path(p, root), str(p)) for p in root.rglob("*.olean"))
    exe = exporter_command()
    c = collections.Counter
    stats = {k: c() for k in ("kind", "kind_status", "body_status", "census", "outcome",
                              "mode", "attr_nonempty", "failure_reason")}
    failures, provenance_bad, schema_bad = [], [], []
    records = out_bytes = max_depth = 0
    timings = c()
    t0 = time.perf_counter()
    for i in range(0, len(pairs), a.batch):
        batch = pairs[i:i + a.batch]
        cmd = [*exe, "--pairs", "--env-or-scan", "--timings"]
        if a.proofs:
            cmd.append("--include-proofs")
        for m, p in batch:
            cmd += [m, p]
        proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
        out_bytes += len(proc.stdout.encode())
        for line in proc.stdout.splitlines():
            r = json.loads(line)
            records += 1
            try:
                check_record_schema(r)
            except ValueError as exc:
                schema_bad.append((r.get("name"), str(exc)))
            stats["kind"][r["kind"]] += 1
            stats["kind_status"][r["kind_status"]] += 1
            stats["body_status"][r["body_status"]] += 1
            stats["census"][r["axiom_census"]["transitive_status"]] += 1
            for key in ("simp", "instance", "coe", "ext"):
                if r["attributes"].get(key):
                    stats["attr_nonempty"][key] += 1
            for side in ("type", "body"):
                s = r["tree_stats"][side]
                if s:
                    max_depth = max(max_depth, s["max_depth"])
        receipts = parse_export_receipts(proc.stderr)
        seen = {rc.get("module_identity") for rc in receipts}
        for m, _ in batch:
            if m not in seen:
                failures.append({"module": m, "reason": f"no-receipt rc={proc.returncode}",
                                 "stderr": proc.stderr[-300:]})
                stats["failure_reason"]["no-receipt"] += 1
        for rc in receipts:
            stats["outcome"][rc["process_outcome"]] += 1
            stats["mode"][rc.get("extraction_mode")] += 1
            for k, v in (rc.get("timings") or {}).items():
                if isinstance(v, (int, float)):
                    timings[k] += v
            if rc["process_outcome"] != "emitted":
                failures.append({"module": rc.get("module_identity"),
                                 "reason": rc["process_outcome"], "error": rc.get("error")})
                stats["failure_reason"][rc["process_outcome"]] += 1
            elif rc.get("environment_error"):
                stats["failure_reason"]["env-import-failed-scanned"] += 1
                failures.append({"module": rc.get("module_identity"),
                                 "reason": "env-import-failed-scanned",
                                 "error": rc["environment_error"][:300]})
            probs = provenance_problems(rc, rc.get("module_identity"))
            if probs:
                provenance_bad.append((rc.get("module_identity"), probs))
    summary = {
        "lib_root": str(root), "modules": len(pairs), "records": records,
        "stdout_bytes": out_bytes, "max_tree_depth": max_depth,
        "wall_s": round(time.perf_counter() - t0, 3), "batch": a.batch,
        "include_proofs": a.proofs, "exporter": exe,
        **{k: dict(v) for k, v in stats.items()},
        "timings_sum": dict(timings), "failures": failures,
        "provenance_problems": provenance_bad, "schema_problems": schema_bad,
    }
    a.out.write_text(json.dumps(summary, indent=1, sort_keys=True))
    print(json.dumps({k: v for k, v in summary.items() if k not in ("failures",)}, indent=1)[:4000])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
