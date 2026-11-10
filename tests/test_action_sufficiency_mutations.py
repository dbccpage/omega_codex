"""Statement mutations of ActionSufficiency that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports WitnessedDifference.ProposalAdmissionBridge, so the library must
be built (LEAN_PATH points at .lake/build/lib/lean) before the mutants are compiled.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ActionSufficiency.lean"

MUTATIONS = {
    "M1_act_min_zero": [
        "solvesAct t ∧ worst t = 1)",
        "solvesAct t ∧ worst t = 0)"
    ],
    "M2_identify_min_ten": [
        "solvesId t ∧ worst t = 11)",
        "solvesId t ∧ worst t = 10)"
    ],
    "M3_price_t2_one": [
        "  | .t2 => 10\n",
        "  | .t2 => 1\n"
    ],
    "M4_helly_m3_loses_c": [
        "  | .m3, .c => true\n",
        "  | .m3, .c => false\n"
    ],
    "M5_t1_outcome_m1_flipped": [
        "  | .t1, .m1 => false\n",
        "  | .t1, .m1 => true\n"
    ],
    "M6_iff_drops_listed_policy": [
        "(∃ pi : D → Act, (∀ d, pi d ∈ dflt :: acts) ∧\n",
        "(∃ pi : D → Act,\n"
    ],
    "M7_complete_drops_hypothesis": [
        "(acts : List Act) (dflt : Act) (hcomplete : ∀ a, a ∈ acts) :",
        "(acts : List Act) (dflt : Act) :"
    ],
    "M8_query_drops_full_listing": [
        "(ps : List P) (hall : ∀ p, p ∈ ps) (Q : P → D)",
        "(ps : List P) (Q : P → D)"
    ],
    "M9_class_list_drops_stop": [
        "  [.stop] ++\n",
        "  [] ++\n"
    ],
    "M10_nr_allows_repeats": [
        "!(used.contains t) &&",
        "true &&"
    ],
    "M11_fiber_test_negated": [
        "ps.all (fun p => !(decide (Q p = d)) || allowed p a)",
        "ps.all (fun p => (decide (Q p = d)) || allowed p a)"
    ],
    "M12_t2_alone_cost_one": [
        "worst (.run .t2 .stop .stop) = 10",
        "worst (.run .t2 .stop .stop) = 1"
    ],
    "M13_empty_countermodel_inhabited": [
        "¬ Nonempty (Unit → Empty)",
        "¬ Nonempty (Unit → Unit)"
    ],
    "M14_cost_uses_min": [
        "max (costOf m t) acc",
        "min (costOf m t) acc"
    ]
}



@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ActionSufficiencyMutationTests(unittest.TestCase):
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
            path = tmp / "ActionSufficiencyMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
