"""Statement mutations of FamilyKnowledge that must fail to compile.

Each mutation changes a definition, a table entry, a theorem statement or a negative
fixture so that the statement becomes false. A mutation that still compiles means the
theorem did not carry the content it claims. Gated like the other real-Lean mutation
tests. The module imports nothing beyond Lean core, so the mutants compile with plain
`lean` and no library build is needed first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/FamilyKnowledge.lean"

MUTATIONS = {
    "M1_witness_single_member": [
        "theorem exceeds_three_two : Exceeds [0, 1, 2] [p1, p2] q3 := by\n",
        "theorem exceeds_three_two : Exceeds [0, 1, 2] [p1] q3 := by\n"
    ],
    "M2_p2_table_changed": [
        "def p2 : Nat → Nat := fun x => if x = 0 then 0 else 1\n",
        "def p2 : Nat → Nat := fun x => if x = 1 then 0 else 1\n"
    ],
    "M3_correspondence_not_broken": [
        "¬ Knows [0, 1, 2] [p1, fun x => p2 (swap01 x)] q3 := by\n",
        "¬ Knows [0, 1, 2] [p1, fun x => p2 x] q3 := by\n"
    ],
    "M4_information_count_wrong": [
        "    information [0, 1, 2, 3] [parity] = 2 ∧ ¬ Knows [0, 1, 2, 3] [parity] half := by\n",
        "    information [0, 1, 2, 3] [parity] = 3 ∧ ¬ Knows [0, 1, 2, 3] [parity] half := by\n"
    ],
    "M5_exceeds_iff_separation_clause": [
        "      (∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → ∃ p, p ∈ Q ∧ p x ≠ p y) ∧\n",
        "      (∀ x, x ∈ D → ∀ y, y ∈ D → q x = q y → ∃ p, p ∈ Q ∧ p x ≠ p y) ∧\n"
    ],
    "M6_information_decreases": [
        "    (h : ¬ Knows D Q q) : information D Q < information D (Q ++ [q]) := by\n",
        "    (h : ¬ Knows D Q q) : information D (Q ++ [q]) < information D Q := by\n"
    ],
    "M7_consensus_pair_separated": [
        "    ¬ SigEq [p1, p2] 0 2 ∧ SigEq [p1] 0 2 ∧\n",
        "    SigEq [p1, p2] 0 2 ∧ SigEq [p1] 0 2 ∧\n"
    ],
    "M8_unknown_member_count": [
        "information [0, 1, 2, 3] ([parity] ++ [half]) = 4 := by\n",
        "information [0, 1, 2, 3] ([parity] ++ [half]) = 3 := by\n"
    ],
    "M9_ballot_map_not_injective": [
        "ballots [fun v => 1 - v, fun v => 1 - v] [parity, half]",
        "ballots [fun v => 1 - v, fun _ => 2] [parity, half]"
    ],
    "M10_member_bound_raised": [
        "(h : Exceeds D Q q) (hne : Q ≠ []) : 2 ≤ Q.length := by\n",
        "(h : Exceeds D Q q) (hne : Q ≠ []) : 3 ≤ Q.length := by\n"
    ],
    "M11_duplicate_changes_information": [
        "information D (p :: p :: Q) = information D (p :: Q) :=\n",
        "information D (p :: p :: Q) = information D Q :=\n"
    ],
    "M13_class_rep_ignores_signature": [
        "  ((D.find? fun z => decide (sig Q z = sig Q x)).getD 0)\n",
        "  ((D.find? fun z => decide (z = x)).getD 0)\n"
    ],
    "M12_sincere_ballot_value": [
        "sincere [0, 1, 2, 3] xorPH parity x = 2 ∧ sincere [0, 1, 2, 3] xorPH half x = 2) ∧\n",
        "sincere [0, 1, 2, 3] xorPH parity x = 2 ∧ sincere [0, 1, 2, 3] xorPH half x = 1) ∧\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FamilyKnowledgeMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                result = self._compile(self.original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "FamilyKnowledgeMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
