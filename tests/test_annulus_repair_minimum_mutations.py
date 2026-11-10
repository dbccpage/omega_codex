"""Statement mutations of AnnulusRepairMinimum that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports WitnessedDifference.Obstruction, resolved through LEAN_PATH.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/AnnulusRepairMinimum.lean"

MUTATIONS = {
    "M1_bound_strict": ["theorem residual_lower_bound (f : Fin 6 → Int) : 9 ≤ residual f := by",
                        "theorem residual_lower_bound (f : Fin 6 → Int) : 10 ≤ residual f := by"],
    "M2_primal_residual_literal": ["theorem residual_at_primal : residual primal = 9 := by",
                                   "theorem residual_at_primal : residual primal = 8 := by"],
    "M3_pairing_literal": ["dual e * delta e) = 9 := by", "dual e * delta e) = 8 := by"],
    "M4_circulation_literal": ["theorem circulation_delta : circ delta = 3 := by",
                               "theorem circulation_delta : circ delta = 2 := by"],
    "M5_dual_coefficient_flipped": ["  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => -1 | .e14 => -1 | .e25 => -1",
                                    "  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => -1 | .e14 => -1 | .e25 => 1"],
    "M6_delta_not_closed": ["  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => 0 | .e14 => 0 | .e25 => 0",
                            "  | .e04 => 1 | .e15 => 1 | .e23 => 1 | .e03 => 0 | .e14 => 1 | .e25 => 0"],
    "M7_primal_changed": ["  | 0 => 0 | 1 => -2 | 2 => -1 | 3 => 0 | 4 => -2 | 5 => -1",
                          "  | 0 => 0 | 1 => -2 | 2 => -1 | 3 => 0 | 4 => -2 | 5 => 0"],
    "M8_coboundary_sign": ["def d0 (f : Fin 6 → Int) (e : Edge) : Int := f (tgt e) - f (src e)",
                           "def d0 (f : Fin 6 → Int) (e : Edge) : Int := f (tgt e) + f (src e)"],
    "M9_weight_two": ["def unitW : Edge → Int := fun _ => 1", "def unitW : Edge → Int := fun _ => 2"],
    "M10_triangle_edge_wrong": ["  | .t014 => (.e01, .e14, .e04) | .t034",
                                "  | .t014 => (.e01, .e14, .e03) | .t034"],
    "M11_perturbed_fixture_unperturbed": ["  | .e25 => 0\n  | e => dual e", "  | .e25 => -1\n  | e => dual e"],
    "M12_scaled_pairing_literal": ["dual e * delta e) = 18 ∧", "dual e * delta e) = 17 ∧"],
    "M14_not_exact_statement": ["¬ ∃ f : Fin 6 → Int, ∀ e, d0 f e = delta e", "¬ ∃ f : Fin 6 → Int, ∀ e, d0 f e = d0 primal e"],
    "M15_repair_not_free_statement": ["residual f ≠ 0 := by", "residual f ≠ 9 := by"],
    "M16_zero_literal": ["residual (fun _ => 0) = 9", "residual (fun _ => 0) = 8"],
    "M17_overshoot_literal": ["exactC e * exactC e) = 4", "exactC e * exactC e) = 3"],
    "M18_box_le_eight": ["sumOver allEdges (fun e => y e * delta e) ≤ 9 := by\n  have h", "sumOver allEdges (fun e => y e * delta e) ≤ 8 := by\n  have h"],
    "M13_minimum_wrong_direction": ["theorem residual_minimum (f : Fin 6 → Int) : residual primal ≤ residual f :=",
                                    "theorem residual_minimum (f : Fin 6 → Int) : residual f ≤ residual primal :="]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class AnnulusRepairMinimumMutationTests(unittest.TestCase):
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
            path = tmp / "AnnulusRepairMinimumMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
