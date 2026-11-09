"""Statement mutations of ApartnessSchemaPrices that must fail to compile.

Each mutation swaps the logical price of a schema, drops a decidability
hypothesis, or flips a fixture. A mutation that still compiles means the
theorem did not carry the content it claims. Gated like the other real-Lean
mutation tests. The module is core-only with no project imports, so it is
compiled directly with `lean` (no `lake build` step).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ApartnessSchemaPrices.lean"

MUTATIONS = {
    "M1_cotrans_priced_as_dne": [
        "    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ WLEM := by\n",
        "    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ DNE := by\n"
    ],
    "M2_stability_priced_as_wlem": [
        "    (∀ (X R : Type) (O : DiffObs X R), Stable O) ↔ DNE := by\n",
        "    (∀ (X R : Type) (O : DiffObs X R), Stable O) ↔ WLEM := by\n"
    ],
    "M3_located_priced_as_dne": [
        "    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) → WLEM := by\n",
        "    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) → DNE := by\n"
    ],
    "M4_located_without_decidability": [
        "    [inst : ∀ x y, Decidable (r x y)] : Located r :=\n",
        "    : Located r :=\n"
    ],
    "M5_observer_cotrans_without_decidability": [
        "    [inst : ∀ x y, Decidable (ZeroRel O x y)] : Cotrans (obsApart O) :=\n",
        "    : Cotrans (obsApart O) :=\n"
    ],
    "M6_oriented_edge_cotrans": [
        "    ¬ Cotrans (fun x y : Tri => x = Tri.t0 ∧ y = Tri.t1) := by\n",
        "    Cotrans (fun x y : Tri => x = Tri.t0 ∧ y = Tri.t1) := by\n"
    ],
    "M7_bool_fixture_not_cotrans": [
        "theorem boolObs_cotrans : Cotrans (obsApart boolObs) := by\n",
        "theorem boolObs_cotrans : ¬ Cotrans (obsApart boolObs) := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ApartnessSchemaPricesMutationTests(unittest.TestCase):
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
            path = tmp / "ApartnessSchemaPricesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
