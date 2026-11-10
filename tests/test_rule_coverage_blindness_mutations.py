"""Statement mutations of RuleCoverageBlindness that must fail to compile.

Each mutation changes the countermodel regime, a fixture, a theorem statement or a
Bool-level table so that the statement becomes false. Gated like the other real-Lean
mutation tests. The module imports MinimalSeparation, so LEAN_PATH points at the
built library.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/RuleCoverageBlindness.lean"

MUTATIONS = {
    "M1_regime_without_instance": [
        "def coveredRegime : Regime4 := ⟨2, [1], [(0, [0])], []⟩\n",
        "def coveredRegime : Regime4 := ⟨2, [1], [], []⟩\n"
    ],
    "M2_datum_already_admitted": [
        "    ¬ derivable4 coveredRegime (plug4 holeCtx 1) := by\n",
        "    derivable4 coveredRegime (plug4 holeCtx 1) := by\n"
    ],
    "M3_context_without_hole": [
        "def holeCtx : Ctx4 := ⟨0, [none]⟩\n",
        "def holeCtx : Ctx4 := ⟨0, [some 0]⟩\n"
    ],
    "M4_fixture_rules_cover_form": [
        "      ¬ (derivableWithRules coveredRegime [1] (plug4 c 0) ↔\n          derivableWithRules coveredRegime [1] (plug4 c 1)) :=\n",
        "      ¬ (derivableWithRules coveredRegime [0] (plug4 c 0) ↔\n          derivableWithRules coveredRegime [0] (plug4 c 1)) :=\n"
    ],
    "M5_sealed_blind_flipped": [
        "    separatesAt sealedDerivable true bi bj = false := by\n",
        "    separatesAt sealedDerivable false bi bj = false := by\n"
    ],
    "M6_rival_not_separating": [
        "    separatesAt admissionOnly true true false = true := by\n",
        "    separatesAt admissionOnly true true false = false := by\n"
    ],
    "M7_sealed_behaviour_swapped": [
        "theorem sealed_behaviour_bool : behaviour sealedDerivable = (true, false) := by\n",
        "theorem sealed_behaviour_bool : behaviour sealedDerivable = (false, true) := by\n"
    ],
    "M8_sealed_reading_and": [
        "def sealedDerivable (coverage admission : Bool) : Bool := coverage || admission\n",
        "def sealedDerivable (coverage admission : Bool) : Bool := coverage && admission\n"
    ],
    "M9_behaviour_class_size_wrong": [
        "    (tables.filter fun t => behaviourOf t == (false, false)).length = 4 ∧\n",
        "    (tables.filter fun t => behaviourOf t == (false, false)).length = 3 ∧\n"
    ],
    "M10_table_enumeration_short": [
        "    [false, true].flatMap fun c => [false, true].map fun d => (a, b, c, d)\n",
        "    [false].flatMap fun c => [false, true].map fun d => (a, b, c, d)\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RuleCoverageBlindnessMutationTests(unittest.TestCase):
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
            path = tmp / "RuleCoverageBlindness.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8", timeout=600)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
