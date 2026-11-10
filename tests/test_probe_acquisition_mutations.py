"""Statement mutations of ProbeAcquisition that must fail to compile.

Each mutation changes one statement, definition or fixture so that a stated fact becomes
false. The module imports only FamilyKnowledge, so the mutants compile with plain `lean`
against the built library (`LEAN_PATH=.lake/build/lib/lean`). Gated like the other
real-Lean mutation tests.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ProbeAcquisition.lean"

MUTATIONS = {
    "M1_pair_count_off_by_one": [
        "theorem allPairs_length : ∀ n : Nat, 2 * (allPairs n).length = n * (n - 1) := by\n",
        "theorem allPairs_length : ∀ n : Nat, 2 * (allPairs n).length = n * (n - 1) + 1 := by\n"
    ],
    "M2_lower_bound_at_the_bound": [
        "    (hkk : k < (allPairs n).length) : ∃ p",
        "    (hkk : k ≤ (allPairs n).length) : ∃ p"
    ],
    "M3_exact_cost_strict_inequality_relaxed": [
        "(k : Nat), k < (allPairs n).length →",
        "(k : Nat), k ≤ (allPairs n).length →"
    ],
    "M4_half_square_nonstrict": [
        "    (hkk : 2 * k < n * (n - 1)) :",
        "    (hkk : 2 * k ≤ n * (n - 1)) :"
    ],
    "M5_merge_actor_sends_to_y": [
        "fun z => if z = y then x else z\n",
        "fun z => if z = y then y else z\n"
    ],
    "M7_read_table_ignores_answers": [
        "T.any (fun e => isPair e a b && e.2.2)",
        "T.any (fun e => isPair e a b && !e.2.2)"
    ],
    "M8_pair_match_one_order_only": [
        "(decide (e.1 = y) && decide (e.2.1 = x))\n",
        "false\n"
    ],
    "M9_pair_list_shifted": [
        "  | n + 1 => allPairs n ++ (List.range n).map (fun a => (a, n))\n",
        "  | n + 1 => allPairs n ++ (List.range n).map (fun a => (a, n + 1))\n"
    ],
    "M10_fixed_family_zero_probes": [
        "    Sharp 2 (sameT (runP probe01 (mergeAct 0 1) 1)) (mergeAct 0 1) ∧\n",
        "    Sharp 2 (sameT (runP probe01 (mergeAct 0 1) 0)) (mergeAct 0 1) ∧\n"
    ],
    "M11_promised_count_zero": [
        "    promisedCount 2 2 = 1 ∧\n",
        "    promisedCount 2 2 = 0 ∧\n"
    ],
    "M12_empty_transcript_on_one_point": [
        "theorem empty_transcript_fixes_nothing : ¬ Fixes 2 [] := by",
        "theorem empty_transcript_fixes_nothing : ¬ Fixes 1 [] := by"
    ],
    "M13_fixes_partition_flipped": [
        "∀ y, y < n → (p x = p y ↔ p' x = p' y)",
        "∀ y, y < n → (p x = p y ↔ p' x ≠ p' y)"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ProbeAcquisitionMutationTests(unittest.TestCase):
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
            path = tmp / "ProbeAcquisitionMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
