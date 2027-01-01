"""Replay the candidates an engine run left unchecked, under the same memory cap.

AuthorityEffect: None.

The engine's own replay stops after a fixed number of recovery calls. This
reruns the verifier on only the candidates whose rows carry no generated check,
with a larger recovery budget, in the environment the engine already bound
(its receipt says so). Rows it produces are marked ``replay_mode: standalone``.

    python3 finish_replay.py <batch id> <audit dir> [recovery budget]
"""
from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile
from pathlib import Path

import build_batch as bb
from aleph_ir.infrastructure import memory_cap


def unchecked(candidates: list[dict], rows: list[dict]) -> list[dict]:
    by_id = {r.get("request_id"): r for r in rows}
    return [c for c in candidates
            if not (by_id.get(c["request_id"]) and not by_id[c["request_id"]].get("invalid_candidate")
                    and any(a.get("status") != "not-generated"
                            for a in by_id[c["request_id"]].get("attempts") or []))]


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("batch_id")
    parser.add_argument("audit_dir", type=Path)
    parser.add_argument("budget", nargs="?", type=int, default=400)
    args = parser.parse_args(argv)
    batch_id, audit_dir = args.batch_id, args.audit_dir.resolve()
    if not batch_id.isalnum() or args.budget < 1:
        parser.error("expected an alphanumeric batch ID and a positive recovery budget")
    budget = str(args.budget)
    parent = audit_dir.parent / f"batch_{batch_id}_repair_receipt.json"
    receipt = json.loads(parent.read_text(encoding="utf-8"))
    replay = audit_dir / "replay"
    inputs = [audit_dir / "audit.json", replay / "candidates.json", replay / "rows.json"]
    expected = {e["file"]: e["sha256_uncompressed"] for e in receipt["evidence"]}
    if receipt["batch_id"] != batch_id or any(
        bb.sha256(path) != expected.get(path.name + ".gz") for path in inputs
    ):
        parser.error("audit inputs differ from the parent receipt")
    audit, candidates, rows = [json.loads(path.read_text(encoding="utf-8")) for path in inputs]
    engine = audit["replay"]
    if engine["status"] != "ran" or engine.get("binding", {}).get("status") != "bound":
        parser.error("parent engine replay lacks a bound environment")
    todo = unchecked(candidates, rows)
    if not todo:
        print("All candidates already have checks")
        return 0
    work = Path(f"/tmp/aleph_campaign_batch_{batch_id}")
    out = Path(tempfile.mkdtemp(prefix="finish-", dir=replay))
    (out / "candidates.json").write_text(json.dumps(todo), encoding="utf-8")
    imports = engine["imports"]
    cap = receipt["memory_cap"]["limit_bytes"]
    if not 0 < cap <= memory_cap.DEFAULT_MAX_MEMORY_BYTES:
        parser.error("invalid parent memory cap")
    group = bb.Cgroup("aleph_campaign", cap)
    env = dict(os.environ, PYTHONPATH=str(bb.REPO / "omega_engine" / "alephir"))
    cmd = [sys.executable, "-m", "aleph_ir.entrypoints.verify_replay_cli", str(out / "candidates.json"),
           "--workdir", str(out), "--out", str(out / "rows.json"), "--recovery-budget", budget,
           "--lean", os.path.expanduser("~/.elan/bin/lean"),
           "--lean-path", str(work / ".lake" / "build" / "lib" / "lean")]
    cmd += [a for m in imports for a in ("--import", m)]
    before = group.oom_kills()
    code, output = bb.run_group(cmd, 5400, cwd=work, env=env, preexec_fn=group.join)
    summary = {"todo": len(todo), "exit": code, "oom_kills": group.oom_kills() - before,
               "cgroup_peak_bytes": group.peak(), "recovery_budget": int(budget), "tail": output[-800:]}
    (out / "summary.json").write_text(json.dumps(summary, indent=1), encoding="utf-8")
    if code != 0:
        print(json.dumps({k: v for k, v in summary.items() if k != "tail"}))
        return 1
    fresh = json.loads((out / "rows.json").read_text(encoding="utf-8"))
    requested = {c["request_id"]: (c["left"], c["right"]) for c in todo}
    returned = {r["request_id"]: (r["left"], r["right"]) for r in fresh}
    if len(returned) != len(fresh) or len(requested) != len(todo) or returned != requested:
        parser.error("standalone verifier returned different or duplicate candidates")
    for row in fresh:
        row["replay_mode"] = "standalone"
    done = {r["request_id"] for r in fresh}
    merged = [r for r in rows if r.get("request_id") not in done] + fresh
    merged_path = out / "merged_rows.json"
    merged_path.write_text(json.dumps(merged), encoding="utf-8")
    # The parent receipt and its evidence remain independently reproducible.
    continuation = {
        "batch_id": batch_id,
        "parent_receipt_sha256": bb.sha256(parent),
        "replay_mode": "standalone",
        "finish": summary,
        "evidence": bb.keep(merged_path, out / "rows.json.gz"),
        "verification": bb.verification(candidates, merged),
    }
    receipt_path = out / "continuation.json"
    receipt_path.write_text(json.dumps(continuation, indent=2) + "\n", encoding="utf-8")
    print(receipt_path)
    print(json.dumps({k: v for k, v in continuation["verification"].items() if k != "outcomes"}))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
