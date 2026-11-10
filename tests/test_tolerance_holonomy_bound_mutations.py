"""Statement mutations of ToleranceHolonomyBound that must fail to compile.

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
SOURCE = ROOT / "lean4/WitnessedDifference/ToleranceHolonomyBound.lean"

MUTATIONS = {
    "M1_bound_drops_green": [
        "theorem holonomy_bound (es : List Edge) (h : AllGreen es) :\n",
        "theorem holonomy_bound (es : List Edge) :\n"
    ],
    "M2_bound_strict": [
        "    (hol es).natAbs ≤ tauSum es := by\n",
        "    (hol es).natAbs < tauSum es := by\n"
    ],
    "M3_witness_drops_k_positive": [
        "theorem local_green_global_red (es : List Edge) (m : Nat)\n    (hk : 0 < es.length) (hm : 0 < m)",
        "theorem local_green_global_red (es : List Edge) (m : Nat)\n    (hm : 0 < m)"
    ],
    "M4_witness_drops_m_positive": [
        "(hk : 0 < es.length) (hm : 0 < m) (ht : ∀ e, e ∈ es → m ≤ e.tau) :\n    AllGreen (uniformField m es) ∧\n",
        "(hk : 0 < es.length) (ht : ∀ e, e ∈ es → m ≤ e.tau) :\n    AllGreen (uniformField m es) ∧\n"
    ],
    "M5_sign_definition_false_is_plus": [
        "  | false => -1\n",
        "  | false => 1\n"
    ],
    "M6_hexagon_drift_out_of_tolerance": [
        "List.replicate 6 { pos := true, eps := 1, tau := 2 }",
        "List.replicate 6 { pos := true, eps := 3, tau := 2 }"
    ],
    "M7_hexagon_holonomy_literal": [
        "AllGreen hexagon ∧ hol hexagon = 6 ∧",
        "AllGreen hexagon ∧ hol hexagon = 5 ∧"
    ],
    "M8_off_edge_made_green": [
        "def offEdge : List Edge := [{ pos := true, eps := 5, tau := 2 }]",
        "def offEdge : List Edge := [{ pos := true, eps := 1, tau := 2 }]"
    ],
    "M9_mixed_signs_all_plus": [
        "[{ pos := true, eps := 0, tau := 2 }, { pos := false, eps := 0, tau := 2 },",
        "[{ pos := true, eps := 0, tau := 2 }, { pos := true, eps := 0, tau := 2 },"
    ],
    "M10_sharp_field_ignores_sign": [
        "  es.map (fun e => { e with eps := sgn e.pos * (e.tau : Int) })",
        "  es.map (fun e => { e with eps := (e.tau : Int) })"
    ],
    "M11_zero_tolerance_control_nonzero": [
        "{ pos := true, eps := 1, tau := 0 } ::",
        "{ pos := true, eps := 1, tau := 1 } ::"
    ],
    "M12_m_zero_fixture_uses_one": [
        "AllGreen (uniformField 0 hexagon) ∧ hol (uniformField 0 hexagon) = 0",
        "AllGreen (uniformField 1 hexagon) ∧ hol (uniformField 1 hexagon) = 0"
    ],
    "M13_k_zero_fixture_nonzero": [
        "AllGreen (uniformField 1 []) ∧ hol (uniformField 1 []) = 0",
        "AllGreen (uniformField 1 []) ∧ hol (uniformField 1 []) = 1"
    ],
    "M14_fields_do_not_differ": [
        "hol (zeroField es) ≠ hol (uniformField m es) := by",
        "hol (zeroField es) = hol (uniformField m es) := by"
    ],
    "M15_signed_field_abs_literal": [
        "(hol (uniformField 1 mixed)).natAbs = 4",
        "(hol (uniformField 1 mixed)).natAbs = 2"
    ],
    "M16_sharp_attains_off_by_one": [
        "    (hol (sharpField es)).natAbs = tauSum es := by",
        "    (hol (sharpField es)).natAbs = tauSum es + 1 := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ToleranceHolonomyBoundMutationTests(unittest.TestCase):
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
            path = tmp / "ToleranceHolonomyBoundMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
