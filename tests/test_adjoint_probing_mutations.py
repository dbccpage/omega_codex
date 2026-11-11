"""Statement mutations of AdjointProbing that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports only Lean core; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/AdjointProbing.lean"

MUTATIONS = {
    "M1_centered_drops_nonzero_step": [
        "(x d : Vec c) {t : Int}\n    (ht : t ≠ 0) :\n    centeredProbe",
        "(x d : Vec c) {t : Int} :\n    centeredProbe"
    ],
    "M2_centered_cleared_factor_two": [
        "      4 * (t * dot d (applyGram Q x)) := by",
        "      2 * (t * dot d (applyGram Q x)) := by"
    ],
    "M3_sign_cube_drops_nonzero_step": [
        "theorem sign_cube_recovers {r c : Nat} (Q : Mat r c) (x : Vec c) {t : Int} (ht : t ≠ 0)",
        "theorem sign_cube_recovers {r c : Nat} (Q : Mat r c) (x : Vec c) {t : Int}"
    ],
    "M4_sign_cube_wrong_normaliser": [
        "/ 2 ^ c = applyGram Q x i := by",
        "/ 2 ^ (c + 1) = applyGram Q x i := by"
    ],
    "M5_query_count_halved": [
        "(probeQueries x t).length = 2 ^ (c + 1) := by",
        "(probeQueries x t).length = 2 ^ c := by"
    ],
    "M6_gram_kernel_is_whole_kernel": [
        "applyGram Q x = (fun _ => 0) ↔ mulVec Q x = (fun _ => 0)",
        "applyGram Q x = (fun _ => 0) ↔ x = (fun _ => 0)"
    ],
    "M7_sign_sum_misses_negative_half": [
        "  | _ + 1, g => signSum (fun s => g (consSign 1 s)) + signSum (fun s => g (consSign (-1) s))",
        "  | _ + 1, g => signSum (fun s => g (consSign 1 s)) + signSum (fun s => g (consSign 1 s))"
    ],
    "M8_sign_product_double_count": [
        "signSum (fun s : Vec n => s j * s i) = if j = i then 2 ^ n else 0",
        "signSum (fun s : Vec n => s j * s i) = if j = i then 2 ^ (n + 1) else 0"
    ],
    "M9_fixture_gram_entry": [
        "applyGram Qf xf 1 = -3 :=",
        "applyGram Qf xf 1 = -2 :="
    ],
    "M10_fixture_probe_value": [
        "(fun _ => 1) 1 = -4 := by decide",
        "(fun _ => 1) 1 = -3 := by decide"
    ],
    "M11_mod_two_reads_mod_four": [
        "j % 2 = 0) ∧",
        "j % 4 = 0) ∧"
    ],
    "M12_diagonal_subsample_exact": [
        "* (-1)) / 2 = 2 ∧",
        "* (-1)) / 2 = 1 ∧"
    ],
    "M13_basis_vector_scaled": [
        "def basis {n : Nat} (i : Fin n) : Vec n := fun j => if j = i then 1 else 0",
        "def basis {n : Nat} (i : Fin n) : Vec n := fun j => if j = i then 2 else 0"
    ],
    "M14_recover_drops_oracle_agreement": [
        "    (i : Fin c) (hN : ∀ p, p ∈ probeQueries x t → N p = N' p) :",
        "    (i : Fin c) :"
    ],
    "M15_sign_cube_length_off_by_one": [
        "(signCube n).length = 2 ^ n",
        "(signCube n).length = 2 ^ n + 1"
    ],
    "M16_sign_cube_lists_one_sign": [
        "  | n + 1 => (signCube n).map (consSign 1) ++ (signCube n).map (consSign (-1))\n",
        "  | n + 1 => (signCube n).map (consSign 1) ++ (signCube n).map (consSign 1)\n"
    ],
    "M17_plus_point_is_own_minus_point": [
        "shiftPlus x t s = shiftMinus x t (negSign s) := by",
        "shiftPlus x t s = shiftMinus x t s := by"
    ],
    "M18_minus_points_doubled": [
        "(minusQueries x t).length = 2 ^ c := by",
        "(minusQueries x t).length = 2 ^ (c + 1) := by"
    ],
    "M19_fixture_queries_distinct": [
        "= [1, -1, -1, 1] := by",
        "= [1, -1, 0, 1] := by"
    ],
    "M20_sign_average_double": [
        "signSum (fun s => dot s v * s i) = 2 ^ n * v i := by",
        "signSum (fun s => dot s v * s i) = 2 ^ (n + 1) * v i := by"
    ],
    "M21_self_pairing_missing_square": [
        "dot x (applyGram Q x) = dot (mulVec Q x) (mulVec Q x) := by",
        "dot x (applyGram Q x) = vsum (mulVec Q x) := by"
    ],
    "M22_adjoint_sign_flipped": [
        "dot y (mulVec Q x) = dot (adjVec Q y) x := by",
        "dot y (mulVec Q x) = - dot (adjVec Q y) x := by"
    ],
    "M23_gram_action_doubled": [
        "dot (gram Q i) x = applyGram Q x i := by",
        "dot (gram Q i) x = 2 * applyGram Q x i := by"
    ],
    "M24_gram_diagonal": [
        "gram Q i j = gram Q j i := by",
        "gram Q i j = gram Q i i := by"
    ],
    "M25_sum_not_squared": [
        "    vsum (fun i => f i * f i) = 0 → ∀ i, f i = 0",
        "    vsum (fun i => f i) = 0 → ∀ i, f i = 0"
    ],
    "M26_sign_entries_zero": [
        "∀ i, s i = 1 ∨ s i = -1",
        "∀ i, s i = 1 ∨ s i = 0"
    ],
    "M27_recover_doubled": [
        "(i : Fin c) : recover (sqNorm Q) x t i = applyGram Q x i :=",
        "(i : Fin c) : recover (sqNorm Q) x t i = 2 * applyGram Q x i :="
    ],
    "M28_cube_congr_skips_first_sign": [
        "(∀ s, s ∈ signCube n → g s = h s) → signSum g = signSum h",
        "(∀ s, s ∈ (signCube n).drop 1 → g s = h s) → signSum g = signSum h"
    ],
    "M29_detectable_is_nonzero_input": [
        "applyGram Q x ≠ (fun _ => 0) ↔ mulVec Q x ≠ (fun _ => 0)",
        "applyGram Q x ≠ (fun _ => 0) ↔ x ≠ (fun _ => 0)"
    ],
    "M30_minus_reads_skip_one_point": [
        "(hN : ∀ p, p ∈ minusQueries x t → N p = N' p)",
        "(hN : ∀ p, p ∈ (minusQueries x t).drop 1 → N p = N' p)"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class AdjointProbingMutationTests(unittest.TestCase):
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
            path = tmp / "AdjointProbingMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
