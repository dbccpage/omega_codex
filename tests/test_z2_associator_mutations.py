"""Statement mutations of Z2Associator that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module is core-only; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/Z2Associator.lean"

MUTATIONS = {
    "M1_associator_xy_not_xyz": [
        "def xyz : T3 := fun x y z => x && y && z",
        "def xyz : T3 := fun x y z => x && y"
    ],
    "M2_coboundary_drops_last_term": [
        "b y z ^^ b (x ^^ y) z ^^ b x (y ^^ z) ^^ b x y",
        "b y z ^^ b (x ^^ y) z ^^ b x (y ^^ z)"
    ],
    "M3_pentagon_middle_term_wrong": [
        "(a x y z ^^ a w (x ^^ y) z ^^ a w x y)",
        "(a x y z ^^ a w (x && y) z ^^ a w x y)"
    ],
    "M4_readout_wrong_entry": [
        "def inv (a : T3) : Bool := a true true true ^^ a true false true",
        "def inv (a : T3) : Bool := a true true true ^^ a false false true"
    ],
    "M5_own_neg_made_zero": [
        "def ownNeg : T3 := ofVals3 false false false false false false true false",
        "def ownNeg : T3 := ofVals3 false false false false false false false false"
    ],
    "M6_mut_made_xyz": [
        "def mutTable : T3 := ofVals3 false false false false false false true true",
        "def mutTable : T3 := ofVals3 false false false false false false false true"
    ],
    "M7_headline_claims_coboundary": [
        "theorem xyz_coherent_nontrivial : Coherent xyz ∧ ¬ IsCoboundary xyz :=",
        "theorem xyz_coherent_nontrivial : Coherent xyz ∧ IsCoboundary xyz :="
    ],
    "M8_xyz_readout_zero": [
        "theorem xyz_inv : inv xyz = true := by decide",
        "theorem xyz_inv : inv xyz = false := by decide"
    ],
    "M9_converse_wrong_class": [
        "(a : T3) (hc : Coherent a) (hi : inv a = false) :",
        "(a : T3) (hc : Coherent a) (hi : inv a = true) :"
    ],
    "M10_dichotomy_drops_coherence": [
        "theorem coherent_class_dichotomy (a : T3) (hc : Coherent a) :",
        "theorem coherent_class_dichotomy (a : T3) :"
    ],
    "M11_invariant_drops_hypothesis": [
        "(a : T3) (h : inv a = true) : ¬ IsCoboundary a",
        "(a : T3) : ¬ IsCoboundary a"
    ],
    "M12_zero_table_made_one": [
        "def zeroTable : T3 := fun _ _ _ => false",
        "def zeroTable : T3 := fun _ _ _ => true"
    ],
    "M13_exhaustive_search_claims_match": [
        "    ¬ ∀ x y z : Bool, xyz x y z = cob (ofVals p q r s) x y z := by",
        "    ∀ x y z : Bool, xyz x y z = cob (ofVals p q r s) x y z := by"
    ],
    "M14_coherent_add_drops_hypothesis": [
        "(ha : Coherent a) (hc : Coherent c)",
        "(hc : Coherent c)"
    ],
    "M15_inv_add_and_not_xor": [
        "inv (fun x y z => a x y z ^^ c x y z) = (inv a ^^ inv c) := by",
        "inv (fun x y z => a x y z ^^ c x y z) = (inv a && inv c) := by"
    ],
    "M16_xor_five_drops_last_composite_term": [
        "((A1 ^^ A2) ^^ (B1 ^^ B2)) = ((C1 ^^ C2) ^^ (D1 ^^ D2) ^^ (E1 ^^ E2)) := by",
        "((A1 ^^ A2) ^^ (B1 ^^ B2)) = ((C1 ^^ C2) ^^ (D1 ^^ D2)) := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class Z2AssociatorMutationTests(unittest.TestCase):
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
            path = tmp / "Z2AssociatorMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
