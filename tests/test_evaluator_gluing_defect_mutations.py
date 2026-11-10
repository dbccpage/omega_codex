"""Statement mutations of EvaluatorGluingDefect that must fail to compile.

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
SOURCE = ROOT / "lean4/WitnessedDifference/EvaluatorGluingDefect.lean"

MUTATIONS = {
    "M1_dl_sign_flipped": [
        "def dl (a b g : Bool) : Int := b2i g - b2i (a && b)",
        "def dl (a b g : Bool) : Int := b2i (a && b) - b2i g"
    ],
    "M2_ngd_wrong_polarity": [
        "def ngd (t : EvalTriple) : Bool := loc t && !t.eg",
        "def ngd (t : EvalTriple) : Bool := loc t && t.eg"
    ],
    "M3_lggr_literal": [
        "theorem lggr_triple_delta : delta ⟨true, true, false⟩ = -1",
        "theorem lggr_triple_delta : delta ⟨true, true, false⟩ = 1"
    ],
    "M4_gap_identity_wrong_sign": [
        "    (cnt gpass l : Int) - cnt loc l = sumDelta l := by",
        "    (cnt loc l : Int) - cnt gpass l = sumDelta l := by"
    ],
    "M5_moment_plus_two_ngd": [
        "    (egd l : Int) + sumDelta l = 2 * cnt pgd l := by",
        "    (egd l : Int) + sumDelta l = 2 * cnt ngd l := by"
    ],
    "M6_egd_zero_wrong_iff": [
        "egd l = 0 ↔ ∀ t, t ∈ l → zdr t = true",
        "egd l = 0 ↔ ∀ t, t ∈ l → ngd t = false"
    ],
    "M7_ngd_bound_global": [
        "theorem ngd_le_local_passes (l : List EvalTriple) : cnt ngd l ≤ cnt loc l",
        "theorem ngd_le_local_passes (l : List EvalTriple) : cnt ngd l ≤ cnt gpass l"
    ],
    "M8_failures_missing_lrgr": [
        "    cnt gfail l = cnt ngd l + cnt lrgr l := by",
        "    cnt gfail l = cnt ngd l := by"
    ],
    "M9_cancellation_egd": [
        "egd cancelSample = 2",
        "egd cancelSample = 0"
    ],
    "M10_dashboard_same_global": [
        "def sampleB : List EvalTriple := [⟨true, true, true⟩, ⟨true, true, true⟩]",
        "def sampleB : List EvalTriple := [⟨true, true, true⟩, ⟨true, true, false⟩]"
    ],
    "M11_delta_determines_local_false_claim": [
        "    ∃ x y : EvalTriple, delta x = delta y ∧ loc x ≠ loc y :=\n  ⟨⟨true, true, true⟩, ⟨false, false, false⟩,",
        "    ∃ x y : EvalTriple, delta x = delta y ∧ loc x ≠ loc y :=\n  ⟨⟨true, true, true⟩, ⟨true, true, true⟩,"
    ],
    "M12_packet_local_drops_local": [
        "    (hd : delta x = delta y) (hl : loc x = loc y) : x.eg = y.eg := by",
        "    (hd : delta x = delta y) : x.eg = y.eg := by\n  have hl : loc x = loc y := rfl"
    ],
    "M13_key4_wrong_weight": [
        "  | true, false => 2",
        "  | true, false => 1"
    ],
    "M14_aligned_wrong_iff": [
        "theorem delta_zero_iff_aligned (t : EvalTriple) : delta t = 0 ↔ loc t = t.eg",
        "theorem delta_zero_iff_aligned (t : EvalTriple) : delta t = 0 ↔ loc t = !t.eg"
    ],
    "M15_copied_validator_drops_peer": [
        "theorem copied_validator_collapses_with_passing_peer (v : Bool) :\n    delta ⟨v, true, v⟩ = 0",
        "theorem copied_validator_collapses_with_passing_peer (v : Bool) (p : Bool) :\n    delta ⟨v, p, v⟩ = 0"
    ],
    "M16_green_mixed_drops_green": [
        "    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')\n    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) (hmix : Eg c ≠ Eg c') :\n    ∃ d : Composed Ω₁ Ω₂, (d = c",
        "    (hclass : jointCarrier π₁ π₂ c = jointCarrier π₁ π₂ c')\n    (hmix : Eg c ≠ Eg c') :\n    ∃ d : Composed Ω₁ Ω₂, (d = c"
    ],
    "M17_green_mixed_drops_mix": [
        "    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) (hmix : Eg c ≠ Eg c') :\n    ∃ d : Composed Ω₁ Ω₂, (d = c",
        "    (hgreen : LocallyGreen π₁ π₂ e₁ e₂ c) :\n    ∃ d : Composed Ω₁ Ω₂, (d = c"
    ],
    "M18_strict_gap_nonstrict": [
        "    b2i (Eg c) + b2i (Eg c') <\n      localC",
        "    b2i (Eg c) + b2i (Eg c') >\n      localC"
    ],
    "M19_gap_positive_defect": [
        "      deltaC π₁ π₂ e₁ e₂ Eg d = -1 := by\n  have hgreen'",
        "      deltaC π₁ π₂ e₁ e₂ Eg d = 1 := by\n  have hgreen'"
    ],
    "M20_three_ngd_sum": [
        "sumDelta [tLggr, tLggr, tLggr] = -3",
        "sumDelta [tLggr, tLggr, tLggr] = -1"
    ],
    "M21_bool_key_to_fin4": [
        "    ¬ ∃ f : EvalTriple → Bool, ∀ x y, (f x = f y ↔ diagClass x = diagClass y) := by",
        "    ¬ ∃ f : EvalTriple → Fin 4, ∀ x y, (f x = f y ↔ diagClass x = diagClass y) := by"
    ],
    "M22_three_key_to_fin4": [
        "    ¬ ∃ f : EvalTriple → Fin 3, ∀ x y, (f x = f y ↔ diagClass x = diagClass y) := by",
        "    ¬ ∃ f : EvalTriple → Fin 4, ∀ x y, (f x = f y ↔ diagClass x = diagClass y) := by"
    ],
    "M23_trichotomy_drops_zero": [
        "    delta t = -1 ∨ delta t = 0 ∨ delta t = 1 := by",
        "    delta t = -1 ∨ delta t = 1 := by"
    ],
    "M24_balance_with_zdr": [
        "sumDelta l = 0 ↔ cnt ngd l = cnt pgd l",
        "sumDelta l = 0 ↔ cnt ngd l = cnt zdr l"
    ],
    "M25_lrgr_iff_pgd": [
        "cnt ngd l < cnt gfail l ↔ ∃ t, t ∈ l ∧ lrgr t = true",
        "cnt ngd l < cnt gfail l ↔ ∃ t, t ∈ l ∧ pgd t = true"
    ],
    "M26_packet_without_loc": [
        "(kindOf x = kindOf y ∧ loc x = loc y) ↔ diagClass x = diagClass y",
        "kindOf x = kindOf y ↔ diagClass x = diagClass y"
    ],
    "M27_sample_form_wrong_defect": [
        "∃ d : Composed Ω₁ Ω₂, d ∈ sample ∧ deltaC π₁ π₂ e₁ e₂ Eg d = -1",
        "∃ d : Composed Ω₁ Ω₂, d ∈ sample ∧ deltaC π₁ π₂ e₁ e₂ Eg d = 1"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class EvaluatorGluingDefectMutationTests(unittest.TestCase):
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
            path = tmp / "EvaluatorGluingDefectMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
