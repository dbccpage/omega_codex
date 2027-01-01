"""Replay the candidates an engine run left unchecked, under the same memory cap.

AuthorityEffect: None.

The engine's own replay stops after a fixed number of recovery calls. This
reruns the verifier on only the candidates whose rows carry no generated check,
with a larger recovery budget, in the environment the engine already bound
(its receipt says so). Rows it produces are marked ``replay_mode: standalone``.

    python3 finish_replay.py <batch id> <audit dir> [recovery budget]
"""
from __future__ import annotations

import gzip
import json
import os
import sys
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
    batch_id, audit_dir = argv[0], Path(argv[1])
    budget = argv[2] if len(argv) > 2 else "400"
    replay = audit_dir / "replay"
    candidates = json.loads((replay / "candidates.json").read_text(encoding="utf-8"))
    rows = json.loads((replay / "rows.json").read_text(encoding="utf-8"))
    todo = unchecked(candidates, rows)
    work = Path(f"/tmp/aleph_campaign_batch_{batch_id}")
    out = replay / "finish"
    out.mkdir(exist_ok=True)
    (out / "candidates.json").write_text(json.dumps(todo), encoding="utf-8")
    imports = [l.split(" ", 1)[1] for l in (replay / "lean" / "Trial.lean").read_text(encoding="utf-8").splitlines()
               if l.startswith("import ")]
    cap = memory_cap.parse_size("2G")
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
    for row in fresh:
        row["replay_mode"] = "standalone"
    done = {r["request_id"] for r in fresh}
    merged = [r for r in rows if r.get("request_id") not in done] + fresh
    merged_path = out / "merged_rows.json"
    merged_path.write_text(json.dumps(merged), encoding="utf-8")
    receipt_path = bb.HERE / f"batch_{batch_id}_receipt.json"
    receipt = json.loads(receipt_path.read_text(encoding="utf-8"))
    evidence = bb.HERE / f"evidence_{batch_id}"
    receipt["evidence"] = [e for e in receipt["evidence"] if e["file"] != "rows.json.gz"]
    receipt["evidence"].append(bb.keep(merged_path, evidence / "rows.json.gz"))
    receipt["replay"]["finish"] = {k: v for k, v in summary.items() if k != "tail"}
    receipt["replay"]["finish"]["rows_replayed_standalone"] = len(fresh)
    receipt["verification"] = bb.verification(candidates, merged)
    receipt_path.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in receipt["verification"].items() if k != "outcomes"}))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
