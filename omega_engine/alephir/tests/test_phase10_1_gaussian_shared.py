"""Phase 10.1B regression witness: GaussianIntegers' 245 MB proof line.

AuthorityEffect: None.

`Aleph.Arithmetic.Gaussian.cm_gauss_drop_inj_z5._proof_1_1` exported as a tree
(`--include-internal --include-proofs`) is one 245,256,236-byte JSON line
(T100 trial, 2026-12-30); exported with `--shared-exprs` it is a node table.
This test exports the module with `--shared-exprs` only and checks, without
expanding anything, that the line stays small while the tree it encodes is
large: the size of the expansion is computed over the table (count per node,
children counted with multiplicity).

Needs ``lean`` 4.35 on PATH and, in ``fm/lean``,
``lake build aleph-export-ir 'Aleph.«0.1.5.3.0.GaussianIntegers»'``.
"""
from __future__ import annotations

import json
import shutil
import subprocess
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
LEAN_DIR = REPO / "fm" / "lean"
LIB = LEAN_DIR / ".lake" / "build" / "lib" / "lean"
EXPORT = LEAN_DIR / ".lake" / "build" / "bin" / "aleph-export-ir"
MODULE = "Aleph.«0.1.5.3.0.GaussianIntegers»"
OLEAN = LIB / "Aleph" / "0.1.5.3.0.GaussianIntegers.olean"
TARGET = "Aleph.Arithmetic.Gaussian.cm_gauss_drop_inj_z5._proof_1_1"
READY = bool(shutil.which("lean")) and EXPORT.exists() and OLEAN.exists()


def child_positions(tag: str) -> tuple[int, ...]:
    """Same as Rust `domain::expr::child_positions`."""
    return {"@": (1, 2), "lam": (2, 3), "pi": (2, 3), "let": (2, 3, 4), "proj": (3,)}.get(tag, ())


@unittest.skipUnless(READY, "needs lean, aleph-export-ir and the GaussianIntegers olean in fm/lean")
class GaussianProofStaysShared(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        p = subprocess.run([str(EXPORT), "--pairs", MODULE, str(OLEAN), "--include-internal", "--include-proofs",
                            "--shared-exprs"], capture_output=True, text=True, check=True)
        cls.lines = [l for l in p.stdout.splitlines() if l.strip()]

    def test_proof_line_is_small_and_encodes_a_large_tree(self) -> None:
        line = next(l for l in self.lines if json.loads(l)["name"] == TARGET)
        self.assertLess(len(line), 1_000_000, "shared proof line must stay under 1 MB")
        rec = json.loads(line)
        self.assertEqual(rec["expr_encoding"], "shared-dag/v1")
        self.assertIsNone(rec["body_tree"])
        nodes = rec["expr_nodes"]
        size = []
        for i, node in enumerate(nodes):
            kids = [node[k] for k in child_positions(node[0]) if k < len(node)]
            for k in kids:
                self.assertLess(k, i, "children precede their parent")
            size.append(1 + sum(size[k] for k in kids))
        body = size[rec["body_root"]]
        self.assertGreater(body, 1_000_000, f"expanded proof has {body} nodes")
        self.assertGreater(body, 100 * len(nodes), "the table shares heavily")

    def test_every_line_is_bounded(self) -> None:
        self.assertLess(max(len(l) for l in self.lines), 1_000_000)


if __name__ == "__main__":
    unittest.main()
