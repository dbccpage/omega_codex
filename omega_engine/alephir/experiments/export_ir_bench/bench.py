"""Wall time, peak child RSS and output size of one exporter command.

AuthorityEffect: None.

Usage: python3 bench.py REPEATS -- CMD ...
Prints one JSON object. Peak RSS is ru_maxrss of each child (Linux: KiB),
measured in a fresh python process per run so children do not share it.
"""
from __future__ import annotations

import json
import subprocess
import sys
import time

CHILD = r"""
import resource, subprocess, sys, time, json
t = time.perf_counter()
p = subprocess.run(sys.argv[1:], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
dt = time.perf_counter() - t
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
print(json.dumps({"rc": p.returncode, "wall_s": dt, "peak_rss_kib": ru.ru_maxrss,
                  "stdout_bytes": len(p.stdout), "stdout_lines": p.stdout.count(b"\n"),
                  "stderr_tail": p.stderr.decode("utf-8", "replace")[-2000:]}))
"""


def main(argv: list[str]) -> int:
    repeats = int(argv[0])
    cmd = argv[argv.index("--") + 1:]
    runs = []
    for _ in range(repeats):
        out = subprocess.run([sys.executable, "-c", CHILD, *cmd],
                             stdout=subprocess.PIPE, check=True).stdout
        runs.append(json.loads(out))
    walls = sorted(r["wall_s"] for r in runs)
    print(json.dumps({"cmd": cmd, "repeats": repeats, "runs": runs,
                      "wall_s_min": walls[0], "wall_s_median": walls[len(walls) // 2],
                      "wall_s_max": walls[-1],
                      "peak_rss_kib_max": max(r["peak_rss_kib"] for r in runs)}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
