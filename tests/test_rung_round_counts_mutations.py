"""Statement mutations of RungRoundCounts that must fail to compile.

Each mutation changes one theorem statement, one definition, one table entry or one
fixture so that a stated fact becomes false, or drops a hypothesis the statement needs.
A mutation that still compiles means the module did not carry the content it claims.
Gated like the other real-Lean mutation tests. The module imports RungIso, so the
mutants compile with plain `lean` against the built library
(`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/RungRoundCounts.lean"

MUTATIONS = {
    "M1_growth_weight_inverted": [
        "def growthW (r r' : RungRegime) : Nat := if r'.data = r.data then 0 else 1\n",
        "def growthW (r r' : RungRegime) : Nat := if r'.data = r.data then 1 else 0\n"
    ],
    "M2_split_fixture_rest_two": [
        "growths genesisRegime splitHistory = 2 ∧ rest genesisRegime splitHistory = 1 ∧\n",
        "growths genesisRegime splitHistory = 2 ∧ rest genesisRegime splitHistory = 2 ∧\n"
    ],
    "M3_rest_counted_without_rest_term": [
        "      rungElems r = rungElems b + growths b h + rest b h := by\n",
        "      rungElems r = rungElems b + growths b h := by\n"
    ],
    "M4_growths_counted_without_base": [
        "    ∀ b r : RungRegime, replayRung h b = some r → r.data = b.data + growths b h := by\n",
        "    ∀ b r : RungRegime, replayRung h b = some r → r.data = growths b h := by\n"
    ],
    "M5_naming_bound_without_after": [
        "naming t r ≤ naming t b + after t b h := by\n",
        "naming t r ≤ naming t b := by\n"
    ],
    "M6_tail_forced_drops_empty_base": [
        "(hr : replayRung h b = some r) (hb : naming t b = 0) (hn : naming t r = rest b h) :\n",
        "(hr : replayRung h b = some r) (hn : naming t r = rest b h) :\n"
    ],
    "M7_pinned_two_rest_rounds": [
        "    rest genesisRegime h = 1 ∧ after 1 genesisRegime h = 1 := by\n",
        "    rest genesisRegime h = 2 ∧ after 1 genesisRegime h = 1 := by\n"
    ],
    "M8_no_return_drops_change": [
        "Clean b) (hs : stepRung b e = some b')\n    (hch : b' ≠ b) (hr : replayRung h b' = some r)\n",
        "Clean b) (hs : stepRung b e = some b')\n    (hr : replayRung h b' = some r)\n"
    ],
    "M9_recurrence_changes_one": [
        "    r₂ = r₁ ∧ changes r₁ h₂ = 0 := by\n",
        "    r₂ = r₁ ∧ changes r₁ h₂ = 1 := by\n"
    ],
    "M10_counts_of_class_rest_shifted": [
        "(σ : WitnessedDifference.RungIso.Iso r r') :\n    changes b h = changes b h' ∧ growths b h = growths b h' ∧ rest b h = rest b h' := by\n",
        "(σ : WitnessedDifference.RungIso.Iso r r') :\n    changes b h = changes b h' ∧ growths b h = growths b h' ∧ rest b h = rest b h' + 1 := by\n"
    ],
    "M11_late_base_names_nothing": [
        "naming 1 lateReqBase = 1 ∧",
        "naming 1 lateReqBase = 0 ∧"
    ],
    "M12_stutter_step_changes_regime": [
        "    stepRung baseR2L (.supply 0) = some baseR2L ∧ replayRung [] baseR2L = some baseR2L ∧\n",
        "    stepRung baseR2L (.supply 0) = some genesisRegime ∧ replayRung [] baseR2L = some baseR2L ∧\n"
    ],
    "M13_swap_history_counts_differ": [
        "changes genesisRegime swapHistoryA = 5 ∧ changes genesisRegime swapHistoryB = 5 := by\n",
        "changes genesisRegime swapHistoryA = 5 ∧ changes genesisRegime swapHistoryB = 6 := by\n"
    ],
    "M14_changing_count_bridge_off_by_one": [
        "WitnessedDifference.WdpBatch11.changingCount genesisRegime splitHistory = some 3 ∧\n",
        "WitnessedDifference.WdpBatch11.changingCount genesisRegime splitHistory = some 2 ∧\n"
    ],
    "M15_naming_bound_not_attained": [
        "    naming 1 baseR2L = naming 1 genesisRegime + after 1 genesisRegime pinnedHistoryA ∧\n",
        "    naming 1 baseR2L = naming 1 genesisRegime + after 1 genesisRegime pinnedHistoryA + 1 ∧\n"
    ],
    "M16_still_without_zero_changes": [
        "replayRung h b = some r → changes b h = 0 → r = b := by\n",
        "replayRung h b = some r → r = b := by\n"
    ],
    "M17_tally_append_swapped": [
        "      tally w b (h₁ ++ h₂) = tally w b h₁ + tally w m h₂ := by\n",
        "      tally w b (h₁ ++ h₂) = tally w m h₁ + tally w b h₂ := by\n"
    ],
    "M18_rest_is_growth_function": [
        "      rest b h = WitnessedDifference.WdpBatch11.restSumFromState b r := by\n",
        "      rest b h = WitnessedDifference.WdpBatch11.growthCountFromState b r := by\n"
    ],
    "M19_changing_count_is_growths": [
        "      (replayRung h base).map (fun _ => changes base h) := by\n",
        "      (replayRung h base).map (fun _ => growths base h) := by\n"
    ],
    "M20_genesis_counts_rest_shifted": [
        "      rest genesisRegime h = rest genesisRegime h' :=\n",
        "      rest genesisRegime h = rest genesisRegime h' + 1 :=\n"
    ],
    "M21_naming_step_without_after": [
        "naming t r' ≤ naming t r + afterW t r r' := by\n",
        "naming t r' ≤ naming t r := by\n"
    ],
    "M22_elems_iso_off_by_one": [
        "    (σ : Iso r r') : rungElems r = rungElems r' := by\n",
        "    (σ : Iso r r') : rungElems r + 1 = rungElems r' := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RungRoundCountsMutationTests(unittest.TestCase):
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
            path = tmp / "RungRoundCountsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
