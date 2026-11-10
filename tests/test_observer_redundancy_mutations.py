"""Statement mutations of ObserverRedundancy that must fail to compile.

Each mutation changes a threshold, a count definition, a theorem statement or a
negative fixture so that the statement becomes false. A mutation that still compiles
means the theorem did not carry the content it claims. Gated like the other real-Lean
mutation tests. The module imports nothing beyond Lean core, so the mutants compile
with plain `lean`.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ObserverRedundancy.lean"

MUTATIONS = {
    "M1_replacement_threshold_k": [
        "      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k + 1 ≤ redundancy Q x y := by\n"
        "  constructor\n  · intro h x hx y hy hne\n    by_cases hle : k + 1 ≤ redundancy Q x y\n"
        "    · exact hle\n    · exfalso\n      have hk := h (blunt",
        "      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k + 2 ≤ redundancy Q x y := by\n"
        "  constructor\n  · intro h x hx y hy hne\n    by_cases hle : k + 1 ≤ redundancy Q x y\n"
        "    · exact hle\n    · exfalso\n      have hk := h (blunt"
    ],
    "M2_deletion_threshold_k": [
        "theorem deletion_robust_iff (D : List Nat) (Q : List Pres) (q : Pres) (k : Nat) :\n"
        "    (∀ K, Del k Q K → Knows D K q) ↔\n"
        "      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k + 1 ≤ redundancy Q x y := by\n",
        "theorem deletion_robust_iff (D : List Nat) (Q : List Pres) (q : Pres) (k : Nat) :\n"
        "    (∀ K, Del k Q K → Knows D K q) ↔\n"
        "      ∀ x, x ∈ D → ∀ y, y ∈ D → q x ≠ q y → k ≤ redundancy Q x y := by\n"
    ],
    "M3_knows_needs_two_seats": [
        "q x ≠ q y → 0 < redundancy Q x y := by\n  constructor\n  · intro h x hx y hy hne\n"
        "    exact (redundancy_pos_iff_not_sigEq",
        "q x ≠ q y → 1 < redundancy Q x y := by\n  constructor\n  · intro h x hx y hy hne\n"
        "    exact (redundancy_pos_iff_not_sigEq"
    ],
    "M4_sepcount_weight_two": [
        "def sepCount (m : Pres) (x y : Nat) : Nat := if m x = m y then 0 else 1\n",
        "def sepCount (m : Pres) (x y : Nat) : Nat := if m x = m y then 0 else 2\n"
    ],
    "M5_removal_not_strict": [
        "        redundancy R x y < redundancy (K ++ R) x y := by\n",
        "        redundancy R x y ≤ redundancy (K ++ R) x y := by\n"
    ],
    "M6_extension_fixture_harmless_point": [
        "Knows [0, 2] [half] parity ∧ ¬ Knows ([0, 2] ++ [1]) [half] parity := by\n",
        "Knows [0, 2] [half] parity ∧ ¬ Knows ([0, 2] ++ [4]) [half] parity := by\n"
    ],
    "M7_swap02_not_involution": [
        "def swap02 (x : Nat) : Nat := if x = 0 then 2 else if x = 2 then 0 else x\n",
        "def swap02 (x : Nat) : Nat := if x = 0 then 3 else if x = 2 then 0 else x\n"
    ],
    "M8_duplicated_family_threshold": [
        "    (∀ Q', Repl 1 [parity, half, parity, half] Q' → Knows [0, 1, 2, 3] Q' (fun x => x)) ∧\n",
        "    (∀ Q', Repl 2 [parity, half, parity, half] Q' → Knows [0, 1, 2, 3] Q' (fun x => x)) ∧\n"
    ],
    "M9_break_witness_not_breaking": [
        "    ¬ Knows [0, 1, 2, 3] [fun _ => 0, half] (fun x => x) := by\n",
        "    ¬ Knows [0, 1, 2, 3] [parity, half] (fun x => x) := by\n"
    ],
    "M11_swap12_replaced_by_swap02": [
        "    ¬ Knows [0, 1, 2, 3] [fun x => parity (swap12 x), half] (fun x => x) := by\n  refine",
        "    ¬ Knows [0, 1, 2, 3] [fun x => parity (swap02 x), half] (fun x => x) := by\n  refine"
    ],
    "M10_removal_count_fixture": [
        "    Knows [0, 1] [fun x => x] (fun x => x) ∧\n    ¬ (∀ x, x ∈ [0, 1]",
        "    Knows [0, 1] [fun _ => 0] (fun x => x) ∧\n    ¬ (∀ x, x ∈ [0, 1]"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ObserverRedundancyMutationTests(unittest.TestCase):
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
            path = tmp / "ObserverRedundancyMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
