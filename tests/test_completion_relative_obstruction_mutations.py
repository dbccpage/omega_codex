"""Statement mutations of CompletionRelativeObstruction that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core, so the mutants compile with plain
`lean` and no library build is needed first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/CompletionRelativeObstruction.lean"

MUTATIONS = {
    "M1_thread_sign_flipped": [
        "  | n + 1 => x n - (-2 : Int) ^ n\n",
        "  | n + 1 => x n + (-2 : Int) ^ n\n"
    ],
    "M2_identity_constant": [
        "3 * x n + 1 = (-2 : Int) ^ n",
        "3 * x n + 2 = (-2 : Int) ^ n"
    ],
    "M3_solvable_wrong_equation": [
        "theorem stage_solvable (n : Nat) : (2 : Int) ^ n ∣ 3 * x n + 1",
        "theorem stage_solvable (n : Nat) : (2 : Int) ^ n ∣ 3 * x n + 2"
    ],
    "M4_compat_wrong_modulus": [
        "theorem stage_compatible (n : Nat) : (2 : Int) ^ n ∣ x (n + 1) - x n",
        "theorem stage_compatible (n : Nat) : (2 : Int) ^ (n + 1) ∣ x (n + 1) - x n"
    ],
    "M5_no_solution_for_shifted": [
        "theorem no_integral_solution (z : Int) : ∃ n : Nat, ¬ ((2 : Int) ^ n ∣ 3 * z + 1)",
        "theorem no_integral_solution (z : Int) : ∃ n : Nat, ¬ ((2 : Int) ^ n ∣ 3 * z + 3)"
    ],
    "M6_shifted_fixture_wrong": [
        "  refine ⟨-1, fun n => ?_⟩",
        "  refine ⟨1, fun n => ?_⟩"
    ],
    "M7_stage_iff_wrong_direction": [
        "    ¬ Factors p D ↔ ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ p a = p b ∧ D a ≠ D b := by",
        "    Factors p D ↔ ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ p a = p b ∧ D a ≠ D b := by"
    ],
    "M8_below_off_by_one": [
        "      ∀ i : Nat, i < m → ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ proj i a = proj i b ∧ D a ≠ D b := by\n  constructor\n  · intro h i hi",
        "      ∀ i : Nat, i ≤ m → ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ proj i a = proj i b ∧ D a ≠ D b := by\n  constructor\n  · intro h i hi"
    ],
    "M9_stage_one_fixture_no_disagreement": [
        "      a.val % 2 ≠ b.val % 2 :=\n  ⟨0, 1,",
        "      a.val % 2 = b.val % 2 :=\n  ⟨0, 1,"
    ],
    "M10_collision_blocks_wrong_conclusion": [
        "(h : ∃ a b : X, p a = p b ∧ D a ≠ D b) : ¬ Factors p D",
        "(h : ∃ a b : X, p a = p b ∧ D a ≠ D b) : Factors p D"
    ],
    "M11_fin_list_incomplete": [
        "def finStates : List (Fin 4) := [0, 1, 2, 3]",
        "def finStates : List (Fin 4) := [0, 2, 3]"
    ],
    "M12_incomplete_fixture_complete": [
        "(¬ ∃ a b : Nat, a ∈ [0] ∧ b ∈ [0]",
        "(¬ ∃ a b : Nat, a ∈ [0, 1] ∧ b ∈ [0, 1]"
    ],
    "M13_stage_zero_not_identity": [
        "    Factors (fun s : Fin 4 => s.val) (fun s : Fin 4 => s.val % 2) := by",
        "    Factors (fun s : Fin 4 => s.val / 2) (fun s : Fin 4 => s.val % 2) := by"
    ],
    "M14_all_exists_instead_of_forall": [
        "      ∀ i : Nat, ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ proj i a = proj i b ∧ D a ≠ D b := by",
        "      ∃ i : Nat, ∃ a b : X, a ∈ xs ∧ b ∈ xs ∧ proj i a = proj i b ∧ D a ≠ D b := by"
    ],
    "M15_contrast_wrong_conjunct": [
        "    (∀ n : Nat, (2 : Int) ^ n ∣ x (n + 1) - x n) ∧\n    (∀ z",
        "    (∀ n : Nat, (3 : Int) ^ n ∣ x (n + 1) - x n) ∧\n    (∀ z"
    ],
    "M16_geosum_base": [
        "  (List.range n).foldl (fun a k => a + (-2 : Int) ^ k) 0",
        "  (List.range n).foldl (fun a k => a + (-2 : Int) ^ k) 1"
    ],
    "M17_collision_blocks_drops_neq": [
        "    (h : ∃ a b : X, p a = p b ∧ D a ≠ D b) : ¬ Factors p D",
        "    (h : ∃ a b : X, p a = p b) : ¬ Factors p D"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CompletionRelativeObstructionMutationTests(unittest.TestCase):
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
            path = tmp / "CompletionRelativeObstructionMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
