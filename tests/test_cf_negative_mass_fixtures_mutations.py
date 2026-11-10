"""Statement mutations of CfNegativeMassFixtures that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core, so the mutants compile with plain
`lean` and no library build is needed first.
"""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/CfNegativeMassFixtures.lean"

MUTATIONS = {
    "M1_packing_dual_strict": [
        "D * sumL b gs ≤ k * sumL (fun c => y c * p c) cs :=",
        "D * sumL b gs < k * sumL (fun c => y c * p c) cs :="
    ],
    "M2_packing_cover_level_zero": [
        "(hcover : ∀ g, g ∈ List.range 64 → 1 ≤",
        "(hcover : ∀ g, g ∈ List.range 64 → 0 ≤"
    ],
    "M3_negpart_wrong": [
        "def negPart (q : Int) : Int := if q < 0 then -q else 0",
        "def negPart (q : Int) : Int := if q < 0 then q else 0"
    ],
    "M4_nmin_dual_wrong_direction": [
        "k * sumL (fun c => y c * p c) cs ≤ D * sumL (fun g => negPart (q g)) gs := by",
        "D * sumL (fun g => negPart (q g)) gs ≤ k * sumL (fun c => y c * p c) cs := by"
    ],
    "M5_incidence_always_one": [
        "if agreeOn (fun _ => true) (cell / 8) (cell % 8) g then 1 else 0",
        "if agreeOn (fun _ => true) (cell / 8) (cell % 8) g then 1 else 1"
    ],
    "M6_pstar_table_entry": [
        "  35, 93, 93, 35, 93, 35, 35, 349,",
        "  36, 93, 93, 35, 93, 35, 35, 349,"
    ],
    "M7_q58_table_entry": [
        "  36, 156, 156, 36, 156, 36, 36, 156,",
        "  36, 156, 156, 36, 156, 36, 37, 156,"
    ],
    "M8_pstar_packing_value": [
        "theorem pstar_packing_optimum : PackingOptimum pstar 540 := by",
        "theorem pstar_packing_optimum : PackingOptimum pstar 541 := by"
    ],
    "M9_q58_nmin_value": [
        "theorem q58_nmin_optimum : NminOptimum q58 96 := by",
        "theorem q58_nmin_optimum : NminOptimum q58 95 := by"
    ],
    "M10_pstar_nmin_dual_entry": [
        "  -2, -1, -2, -2, -2, -2, -4, -3,",
        "  -2, -1, -2, -2, -2, -2, -4, -2,"
    ],
    "M11_cf_gt_twice_factor": [
        "(hw : NminOptimum pstar w) : 2 * w < 768 - v := by",
        "(hw : NminOptimum pstar w) : 4 * w < 768 - v := by"
    ],
    "M12_ranking_cf_flipped": [
        "768 - v2 < 768 - v1 ∧ w1 < w2 := by",
        "768 - v1 < 768 - v2 ∧ w1 < w2 := by"
    ],
    "M13_ranking_nmin_flipped": [
        "768 - v2 < 768 - v1 ∧ w1 < w2 := by",
        "768 - v2 < 768 - v1 ∧ w2 < w1 := by"
    ],
    "M14_q58_cf_equation": [
        "(hw : NminOptimum q58 w) : 768 - v = 2 * w := by",
        "(hw : NminOptimum q58 w) : 768 - v = 3 * w := by"
    ],
    "M15_normalisation_scale": [
        "(∀ c, c ∈ List.range 8 → sumL (fun o => P (8 * c + o)) (List.range 8) = 768) ∧",
        "(∀ c, c ∈ List.range 8 → sumL (fun o => P (8 * c + o)) (List.range 8) = 767) ∧"
    ],
    "M16_forged_fixture_made_genuine": [
        "¬ SignedExt pstar 1 (fn (pstarExt.set 0 0)) := by",
        "¬ SignedExt pstar 1 (fn (pstarExt.set 0 (pstarExt.getD 0 0))) := by"
    ],
    "M17_nmin_optimum_drops_scale": [
        "  ∀ k q, SignedExt P k q → w * k ≤ negMass q",
        "  ∀ k q, SignedExt P k q → w ≤ negMass q"
    ],
    "M18_q58_packing_value": [
        "theorem q58_packing_optimum : PackingOptimum q58 576 := by\n"
        "  refine packing_optimum_of_certificate q58 (fn q58B) (fn q58Y) 576",
        "theorem q58_packing_optimum : PackingOptimum q58 577 := by\n"
        "  refine packing_optimum_of_certificate q58 (fn q58B) (fn q58Y) 577"
    ],
    "M19_pstar_nmin_value": [
        "theorem pstar_nmin_optimum : NminOptimum pstar 75 := by\n"
        "  refine nmin_optimum_of_certificate pstar (fn pstarExt) (fn pstarN) 75 2",
        "theorem pstar_nmin_optimum : NminOptimum pstar 74 := by\n"
        "  refine nmin_optimum_of_certificate pstar (fn pstarExt) (fn pstarN) 74 2"
    ],
    "M20_no_signalling_clause_trivial": [
        "      = sumL (fun o => P (8 * c2 + o) *\n"
        "        (if agreeOn (shared c1) c2 o g then 1 else 0)) (List.range 8))",
        "      = sumL (fun o => P (8 * c1 + o) *\n"
        "        (if agreeOn (shared c2) c1 o g then 1 else 0)) (List.range 8))"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CfNegativeMassFixturesMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        # One compile of this module takes tens of seconds (kernel-evaluated 64-term
        # checks), so the mutants are compiled in parallel and judged afterwards.
        for label, (old, new) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        workers = max(1, min(4, os.cpu_count() or 1))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            codes = dict(zip(MUTATIONS, pool.map(
                lambda pair: self._compile(self.original.replace(pair[0], pair[1], 1)).returncode,
                MUTATIONS.values())))
        for label, code in codes.items():
            with self.subTest(label=label):
                self.assertNotEqual(code, 0, label + " still compiles")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "CfNegativeMassFixturesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
