"""Statement mutations of DiagonalFlip that must fail to compile.

Each mutation changes the diagonal definition, the flip, a theorem statement, or a negative
fixture so that the statement becomes false. A mutation that still compiles means the
theorem did not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core, so plain `lean` compiles the mutants.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/DiagonalFlip.lean"

MUTATIONS = {
    "M1_diagonal_without_flip": [
        "  fun i => flip (F i i)\n",
        "  fun i => F i i\n"
    ],
    "M2_flip_fixes_zero": [
        "  if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩\n",
        "  if x.val = 0 then ⟨0, by omega⟩ else ⟨0, by omega⟩\n"
    ],
    "M3_bool_instance_identity_flip": [
        "  no_onto_family (fun b => !b) not_fixed_point_free F\n",
        "  no_onto_family (fun b => b) not_fixed_point_free F\n"
    ],
    "M4_not_fixed_point_free_false": [
        "theorem not_fixed_point_free : ∀ b : Bool, (!b) ≠ b := by decide\n",
        "theorem not_fixed_point_free : ∀ b : Bool, (!b) = b := by decide\n"
    ],
    "M5_fin_bound_weakened": [
        "theorem fin_family_not_onto (c : Nat) (hc : 2 ≤ c) (S : Nat -> Nat -> Fin c) :\n",
        "theorem fin_family_not_onto (c : Nat) (hc : 1 ≤ c) (S : Nat -> Nat -> Fin c) :\n"
    ],
    "M6_unit_fixture_not_onto": [
        "    ∀ g : Nat -> Unit, ∃ n, (fun (_ _ : Nat) => ()) n = g :=\n",
        "    ∀ g : Nat -> Unit, ∃ n, (fun (_ _ : Nat) => ()) n ≠ g :=\n"
    ],
    "M7_fin_one_fixture_two": [
        "    ∀ g : Nat -> Fin 1, ∃ n, (fun (_ _ : Nat) => (0 : Fin 1)) n = g := by\n",
        "    ∀ g : Nat -> Fin 2, ∃ n, (fun (_ _ : Nat) => (0 : Fin 2)) n = g := by\n"
    ],
    "M8_self_hosting_dropped_negation": [
        "    ¬ ∃ code : Nat, ∀ n : Nat, eval code n = !(eval n n) := by\n",
        "    ¬ ∃ code : Nat, ∀ n : Nat, eval code n = (eval n n) := by\n"
    ],
    "M10_instance_dropped_negation": [
        "    ¬ ∃ c0 : Code, ∀ x : Code, eval c0 x = !(eval x x) := by\n",
        "    ¬ ∃ c0 : Code, ∀ x : Code, eval c0 x = (eval x x) := by\n"
    ],
    "M11_seq_witness_row_equal": [
        "    ∃ d : Nat -> Fin c, ∀ n, S n ≠ d :=\n",
        "    ∃ d : Nat -> Fin c, ∀ n, S n = d :=\n"
    ],
    "M9_identity_flip_fixture_ne": [
        "    ∃ i : Nat, (fun (_ _ : Nat) => true) i = diagFlip (fun b : Bool => b) (fun (_ _ : Nat) => true) :=\n",
        "    ∃ i : Nat, (fun (_ _ : Nat) => true) i = diagFlip (fun b : Bool => !b) (fun (_ _ : Nat) => true) :=\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class DiagonalFlipMutationTests(unittest.TestCase):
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
            path = tmp / "DiagonalFlipMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
