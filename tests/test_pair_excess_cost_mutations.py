"""Statement mutations of PairExcessCost that must fail to compile.

Each mutation weakens, strengthens, or drops one hypothesis or conclusion of a
seed-22 cost or reachability theorem. A mutation that still compiles means the
theorem did not carry the content it claims. Gated like the other real-Lean
mutation tests.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/PairExcessCost.lean"

MUTATIONS = {
    "M1_fewest_lower_bound_strict": [
        "      ∀ H k, Same H G → Reach empty H k → phi G ≤ k := by\n",
        "      ∀ H k, Same H G → Reach empty H k → phi G + 1 ≤ k := by\n"
    ],
    "M2_step_phi_never_rises": [
        "theorem Step.phi_le {G H : St} (st : Step G H) : phi H ≤ phi G + 1 := by\n",
        "theorem Step.phi_le {G H : St} (st : Step G H) : phi H ≤ phi G := by\n"
    ],
    "M3_step_returns": [
        "theorem Step.not_same {G H : St} (st : Step G H) : ¬ Same G H := by\n",
        "theorem Step.not_same {G H : St} (st : Step G H) : Same G H := by\n"
    ],
    "M4_two_changes_no_return": [
        "theorem two_changes_return : Reach oneTerm pairState 2 ∧ Same pairState oneTerm := by\n",
        "theorem two_changes_return : Reach oneTerm pairState 2 ∧ ¬ Same pairState oneTerm := by\n"
    ],
    "M5_fixture_phi_is_size": [
        "theorem fixture_phi_lt_size : phi pairState < pairState.size ∧ phi pairState = 1 := by\n",
        "theorem fixture_phi_lt_size : phi pairState < pairState.size ∧ phi pairState = 3 := by\n"
    ],
    "M6_phi_eq_excess_no_wf": [
        "theorem phi_eq_excess {G : St} (hw : G.WF) :\n",
        "theorem phi_eq_excess {G : St} :\n"
    ],
    "M7_reach_criterion_drop_empty_start": [
        "    ReachR G H ↔ 0 < H.n ∨ G.n = 0 := by\n",
        "    ReachR G H ↔ 0 < H.n := by\n"
    ],
    "M8_bridge_drop_term_count": [
        "    Same G H ↔ G.n = H.n ∧ WdpBatch4.Same22 (excess G) (excess H) :=\n",
        "    Same G H ↔ WdpBatch4.Same22 (excess G) (excess H) :=\n"
    ],
    "M9_first_change_stays_empty": [
        "theorem first_change_adds_term {H : St} (st : Step empty H) : H = empty.addTerm := by\n",
        "theorem first_change_adds_term {H : St} (st : Step empty H) : H = empty := by\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PairExcessCostMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(["lake", "build", "WitnessedDifference.PairExcessCost"], cwd=ROOT, check=True,
                       stdout=subprocess.DEVNULL)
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
            path = tmp / "PairExcessCostMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True)
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
