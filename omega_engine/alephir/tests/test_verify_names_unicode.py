"""Lean identifiers in the replay verifier, and isolation of bad candidates.

AuthorityEffect: None.
"""
from __future__ import annotations

import shutil
import tempfile
import unittest
from pathlib import Path

from aleph_ir.infrastructure.verify_common import LeanEnv
from aleph_ir.infrastructure.verify_names import validate_name
from aleph_ir.infrastructure.verify_replay import verify_pairs

LEAN = shutil.which("lean")


class TestLeanIdentifiers(unittest.TestCase):
    def test_lean_names_are_kept_exactly(self) -> None:
        for name in ("DRE.BoolTerms.zero₂", "α.β₁", "Nat.xᵢ", "ℕ.succ", "Éta.f",
                     "List.head?", "List.get!", "A.b'", "Aleph.«1.2.AlephIR».x"):
            with self.subTest(name=name):
                self.assertEqual(validate_name(name), name)

    def test_unsafe_names_stay_refused(self) -> None:
        for name in ("₂x", "λ", "A.Πx", "A.b c", "A.b;", "A.b\n", "A.(b)", "A.b:=c",
                     "A.b→c", "A..b", "?x", "A.«b #c»", "A.theorem"):
            with self.subTest(name=name):
                with self.assertRaises(ValueError):
                    validate_name(name)


class TestInvalidCandidateIsolation(unittest.TestCase):
    BAD = {"left": "A.b; #exit", "right": "Nat.add_zero", "request_id": "bad"}

    def test_strict_by_default(self) -> None:
        with self.assertRaises(ValueError):
            verify_pairs([self.BAD])

    @unittest.skipUnless(LEAN, "requires lean on PATH")
    def test_mixed_batch_checks_the_valid_pairs(self) -> None:
        good = {"left": "Nat.add_zero", "right": "Nat.add_zero", "request_id": "good"}
        with tempfile.TemporaryDirectory() as td:
            result = verify_pairs([good, self.BAD, dict(good, request_id="good2")],
                                  env=LeanEnv(lean_bin=LEAN, workdir=Path(td)),
                                  isolate_invalid=True)
            trial = (Path(td) / "Trial.lean").read_text(encoding="utf-8")
        self.assertEqual([r["request_id"] for r in result.rows], ["good", "bad", "good2"])
        self.assertTrue(result.rows[1]["invalid_candidate"])
        self.assertEqual(result.rows[1]["class"], "unresolved")
        self.assertNotEqual(result.rows[0]["class"], "unresolved")
        self.assertNotIn("#exit", trial)


if __name__ == "__main__":
    unittest.main()
