"""Statement mutations of RepresentativeCalibration that must fail to compile.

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
SOURCE = ROOT / "lean4/WitnessedDifference/RepresentativeCalibration.lean"

MUTATIONS = {
    "M1_complete_drops_detector_constancy": [
        "theorem calibration_complete (classes : List (List Nat)) (R : List Nat)\n    (spec det : Nat → Bool) (hs : ClassConst classes spec) (hd : ClassConst classes det)\n",
        "theorem calibration_complete (classes : List (List Nat)) (R : List Nat)\n    (spec det : Nat → Bool) (hs : ClassConst classes spec)\n"
    ],
    "M2_sharpness_drops_apartness": [
        "(miss : List Nat) (w : Nat) (hs : ClassConst classes spec)\n    (hap : ∀ c, c ∈ classes → c ≠ miss → Apart c miss)\n    (hmiss : miss ∈ classes) (hw : w ∈ miss) (hmissed",
        "(miss : List Nat) (w : Nat) (hs : ClassConst classes spec)\n    (hmiss : miss ∈ classes) (hw : w ∈ miss) (hmissed"
    ],
    "M3_flip_is_identity": [
        "  if x ∈ miss then !spec x else spec x",
        "  if x ∈ miss then spec x else spec x"
    ],
    "M4_disj_is_legacy_notion": [
        "abbrev Disj (classes : List (List Nat)) : Prop := classes.Pairwise Apart",
        "abbrev Disj (classes : List (List Nat)) : Prop :=\n  ∀ c, c ∈ classes → ∀ d, d ∈ classes → c ≠ d → Apart c d"
    ],
    "M5_lower_bound_off_by_one": [
        "    Meets classes R → classes.length ≤ R.length\n  | [], R, _, _",
        "    Meets classes R → classes.length + 1 ≤ R.length\n  | [], R, _, _"
    ],
    "M6_meets_flipped_to_exists_class_one_probe": [
        "  ∀ c, c ∈ classes → ∃ r, r ∈ R ∧ r ∈ c\n\n/-- `f` and `g` agree",
        "  ∃ c, c ∈ classes ∧ ∃ r, r ∈ R ∧ r ∈ c\n\n/-- `f` and `g` agree"
    ],
    "M7_overlap_fixture_made_disjoint": [
        "¬ ClassConst [[1, 2], [2, 3]] (flipOn [1, 2] (fun _ => false)) := by",
        "¬ ClassConst [[1, 2], [3, 4]] (flipOn [1, 2] (fun _ => false)) := by"
    ],
    "M8_repeated_class_claims_disjoint": [
        "theorem repeated_not_disjoint : ¬ Disj [[1], [1]] := by decide",
        "theorem repeated_not_disjoint : Disj [[1], [1]] := by decide"
    ],
    "M9_nonconstant_det_fixture_agrees_on_class": [
        "      ¬ AgreeOn [0, 1] (fun _ => false) (fun x => x == 1) := by",
        "      AgreeOn [0, 1] (fun _ => false) (fun x => x == 1) := by"
    ],
    "M10_fixture_detector_equals_spec_on_seven": [
        "def fxDet (x : Nat) : Bool := x == 0 || x == 1 || x == 2 || x == 7",
        "def fxDet (x : Nat) : Bool := x == 0 || x == 1 || x == 2 || x == 4"
    ],
    "M11_fixture_probe_list_misses_class": [
        "      Meets fxClasses [0, 1, 3] ∧ AgreeOn [0, 1, 3] fxSpec fxDet := by",
        "      Meets fxClasses [0, 1] ∧ AgreeOn [0, 1, 3] fxSpec fxDet := by"
    ],
    "M12_heads_length_wrong": [
        "theorem heads_length : ∀ classes : List (List Nat), (heads classes).length = classes.length\n",
        "theorem heads_length : ∀ classes : List (List Nat), (heads classes).length = classes.length + 1\n"
    ],
    "M13_converse_drops_probe_hypothesis": [
        "    (hR : ∀ r, r ∈ R → ∃ c, c ∈ classes ∧ r ∈ c)\n    (h : ∀ c, c ∈ classes → AgreeOn c spec det) : AgreeOn R spec det := by",
        "    (h : ∀ c, c ∈ classes → AgreeOn c spec det) : AgreeOn R spec det := by"
    ],
    "M14_valid_iff_meets_drops_apartness": [
        "theorem valid_iff_meets (classes : List (List Nat)) (R : List Nat) (hd : DistinctApart classes)\n",
        "theorem valid_iff_meets (classes : List (List Nat)) (R : List Nat)\n"
    ],
    "M15_overlap_valid_fixture_made_apart": [
        "theorem overlap_valid_not_meets : Valid [[1, 2], [2]] [1] ∧ ¬ Meets [[1, 2], [2]] [1] := by",
        "theorem overlap_valid_not_meets : Valid [[1, 2], [3]] [1] ∧ ¬ Meets [[1, 2], [3]] [1] := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RepresentativeCalibrationMutationTests(unittest.TestCase):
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
            path = tmp / "RepresentativeCalibrationMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
