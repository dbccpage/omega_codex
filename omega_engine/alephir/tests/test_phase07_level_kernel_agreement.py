"""Phase 07: L2a level normalization never merges what Lean's kernel keeps apart.

AuthorityEffect: None.

Random universe levels (``max``/``imax``/``succ`` over three parameters) are
wrapped as declaration types ``(a : Sort u) → (b : Sort v) → (c : Sort w) →
Sort L``. The fixed prefix pins the first-occurrence order, so no universe
relabelling happens and L2a key equality must be level equality. For every
L2a cluster the Rust ``aleph-ir normal-forms`` reports, Lean 4.35 must accept
``(Sort L1 → Prop) = (Sort L2 → Prop) := rfl`` for all members. One Lean run
checks all pairs. Needs ``lean`` on PATH and a built ``aleph-ir``.
"""
from __future__ import annotations

import json
import random
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

from aleph_ir.infrastructure.engine_client import EngineClientError, locate_engine_binary

LEAN = shutil.which("lean")


def _engine() -> Path | None:
    try:
        return locate_engine_binary()
    except EngineClientError:
        return None


def gen(r: random.Random, depth: int):
    pick = r.randrange(2) if depth == 0 else r.randrange(5)
    if pick == 0:
        return ["0"]
    if pick == 1:
        return ["u", r.randrange(3)]
    if pick == 2:
        return ["s", gen(r, depth - 1)]
    tag = "max" if pick == 3 else "imax"
    return [tag, gen(r, depth - 1), gen(r, depth - 1)]


def lean_level(lv) -> str:
    tag = lv[0]
    if tag == "0":
        return "0"
    if tag == "u":
        return "uvw"[lv[1]]
    if tag == "s":
        return f"({lean_level(lv[1])} + 1)"
    return f"({tag} {lean_level(lv[1])} {lean_level(lv[2])})"


def type_tree(lv):
    sort = lambda l: ["sort", l]  # noqa: E731
    return ["pi", 0, sort(["u", 0]), ["pi", 0, sort(["u", 1]), ["pi", 0, sort(["u", 2]), sort(lv)]]]


@unittest.skipUnless(LEAN, "requires lean (4.35) on PATH")
class TestLevelKernelAgreement(unittest.TestCase):
    def test_l2a_level_clusters_are_kernel_defeq(self) -> None:
        engine = _engine()
        self.assertIsNotNone(engine, "aleph-ir binary not built (cargo build in src/alephir)")
        r = random.Random(20261230)
        levels = [gen(r, 4) for _ in range(1500)]
        # hand-picked pairs that L2a merges
        levels += [
            ["max", ["u", 0], ["0"]], ["u", 0],
            ["max", ["u", 0], ["u", 1]], ["max", ["u", 1], ["u", 0]],
            ["imax", ["u", 0], ["s", ["u", 1]]], ["max", ["u", 0], ["s", ["u", 1]]],
            ["imax", ["max", ["u", 0], ["u", 1]], ["u", 2]], ["imax", ["max", ["u", 1], ["u", 0]], ["u", 2]],
        ]
        with tempfile.TemporaryDirectory() as td:
            src = Path(td) / "levels.jsonl"
            with src.open("w", encoding="utf-8") as fh:
                for i, lv in enumerate(levels):
                    fh.write(json.dumps({"module": "P07", "name": f"l{i}", "kind": "def",
                                         "level_params": ["u", "v", "w"],
                                         "type_tree": type_tree(lv)}) + "\n")
            proc = subprocess.run(
                [str(engine), "normal-forms", "--jsonl", str(src), "--limit", "100000",
                 "--member-limit", "100000"],
                capture_output=True, timeout=300,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr.decode()[-2000:])
            payload = json.loads(proc.stdout)["payload"]
            self.assertEqual(payload["schema"], "aleph_ir.normal-forms/v1")
            self.assertEqual(payload["refused"], 0)
            lines = ["universe u v w"]
            pairs = 0
            for cl in payload["l2a_clusters"]:
                idx = [int(m["name"][1:]) for m in cl["members"]]
                first = lean_level(levels[idx[0]])
                for j in idx[1:]:
                    other = lean_level(levels[j])
                    if other == first:
                        continue
                    lines.append(
                        f"example : (Sort {first} → Prop) = (Sort {other} → Prop) := rfl")
                    pairs += 1
            self.assertGreater(pairs, 50, "too few non-trivial merges exercised")
            lean_file = Path(td) / "LevelAgreement.lean"
            lean_file.write_text("\n".join(lines) + "\n", encoding="utf-8")
            res = subprocess.run([LEAN, str(lean_file)], capture_output=True, timeout=600)
            self.assertEqual(
                res.returncode, 0,
                f"Lean rejects an L2a merge ({pairs} pairs):\n" + res.stdout.decode()[-3000:])


if __name__ == "__main__":
    unittest.main()
