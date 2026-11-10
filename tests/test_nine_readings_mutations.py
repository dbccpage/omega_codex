"""Statement mutations of NineReadings that must fail to compile.

Each mutation changes a reading definition, a relation table, a theorem statement,
a status-table entry or a tally so that the stated mathematics becomes false.  A
mutation that still compiles means the theorem did not carry the content it claims.
Gated like the other real-Lean mutation tests.  The module imports
WitnessedDifference.ApartnessSchemaPrices, built in `.lake/build/lib/lean`.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/NineReadings.lean"

MUTATIONS = {
    "M1_edge_loop": [
        "def d2r : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 1\n",
        "def d2r : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 0\n"
    ],
    "M2_tri_made_cotransitive": [
        "def triR : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1\n",
        "def triR : Fin 3 → Fin 3 → Prop := fun x y => x ≠ y\n"
    ],
    "M3_a_implies_d_from_w": [
        "theorem imp_a_d : ∀ S : Setting, A S → D S := fun S h =>\n",
        "theorem imp_a_d : ∀ S : Setting, W S → D S := fun S h =>\n"
    ],
    "M4_d_endpoint_collapsed": [
        "  ¬ ∃ p : Unit → S.X, p () = S.a ∧ p () = S.b\n",
        "  ¬ ∃ p : Unit → S.X, p () = S.a ∧ p () = S.a\n"
    ],
    "M5_f_drops_protection": [
        "def F (S : Setting) : Prop := A S ∧ S.ret S.a S.b ∧ S.prot S.a S.b\n",
        "def F (S : Setting) : Prop := A S ∧ S.ret S.a S.b ∧ S.ret S.a S.b\n"
    ],
    "M6_merger_not_constant": [
        "def constZero : Fin 2 → Fin 2 := fun _ => 0\n",
        "def constZero : Fin 2 → Fin 2 := fun x => x\n"
    ],
    "M7_open_cell_called_implication": [
        "  | .a, .bl => .open_\n",
        "  | .a, .bl => .imp\n"
    ],
    "M8_countermodel_cell_called_implication": [
        "  | .bs, .bc => .counter\n",
        "  | .bs, .bc => .imp\n"
    ],
    "M9_tally_off_by_one": [
        "tally .imp = 17 ∧",
        "tally .imp = 18 ∧"
    ],
    "M10_bl_iff_wrong_reading": [
        "    Bl S ↔ A S :=\n",
        "    Bl S ↔ W S :=\n"
    ],
    "M11_open_cell_decidable_target_changed": [
        "∃ _ : (∀ x y, Decidable (S.r x y)), A S ∧ ¬ Bl S := by",
        "∃ _ : (∀ x y, Decidable (S.r x y)), A S ∧ ¬ Bc S := by"
    ],
    "M12_factorization_iff_ne": [
        "    (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a = b := by\n",
        "    (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a ≠ b := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class NineReadingsMutationTests(unittest.TestCase):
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
            path = tmp / "NineReadingsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
