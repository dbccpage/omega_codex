"""Statement mutations of ObstructionReadings that must fail to compile.

Each mutation changes one definition, one fixture or one theorem statement so that the
mathematics becomes false: the M1 reading, the identification criterion, the cost formula,
a bound, a fewest-changes value, the signed size difference, the remove-first equation,
the idempotence of dedup, or the reordered listing.
A mutation that still compiles means the theorem did not carry the content it claims.
Gated like the other real-Lean mutation tests. The module imports
WitnessedDifference.IdentificationObstruction, so the library build must exist under
.lake/build/lib/lean; the mutants are compiled with plain `lean`.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ObstructionReadings.lean"

MUTATIONS = {
    "M1_loopy_fixture_without_loop": [
        "def loopyWitness : St := ⟨[0, 1, 2], [(0, 0)], 0, 1⟩\n",
        "def loopyWitness : St := ⟨[0, 1, 2], [(1, 2)], 0, 1⟩\n"
    ],
    "M2_m1_forgets_added_loop": [
        "  | _, .addAssertion x y _ _ _ => x = y\n",
        "  | _, .addAssertion x y _ _ _ => x = y ∧ (x, y) ∈ s.A\n"
    ],
    "M3_identify_criterion_one_way": [
        "    HasXrx (s.identify u v) ↔ ((u, v) ∈ s.A ∨ (v, u) ∈ s.A) := by\n",
        "    HasXrx (s.identify u v) ↔ ((u, v) ∈ s.A ∨ (u, v) ∈ s.A) := by\n"
    ],
    "M4_m1_iff_m2_with_wf_in_place_of_loop_freeness": [
        "theorem m1_iff_m2_of_loopFree {s s' : St} (st : Step17 s s') (hs : LoopFree s) :\n",
        "theorem m1_iff_m2_of_loopFree {s s' : St} (st : Step17 s s') (hs : s.WF) :\n"
    ],
    "M5_lostA_merged_counts_one": [
        "def lostA (s : St) : Nat := if s.a = s.b then 2 else miss s s.a s.b\n",
        "def lostA (s : St) : Nat := if s.a = s.b then 1 else miss s s.a s.b\n"
    ],
    "M6_lower_bound_A_tighter": [
        "(h : Reach17 givenA t n) : costA t ≤ n + 3 := by\n",
        "(h : Reach17 givenA t n) : costA t ≤ n + 2 := by\n"
    ],
    "M7_bound_B_claimed_to_fail_at_seven": [
        "      ¬ ∀ (t : St) (n : Nat), ReachAll givenB t n → costB t ≤ n + 4 := by\n",
        "      ¬ ∀ (t : St) (n : Nat), ReachAll givenB t n → costB t ≤ n + 7 := by\n"
    ],
    "M8_oneTerm_in_one_change": [
        "theorem fewest_oneTerm : FewestChanges oneTerm 2 :=\n",
        "theorem fewest_oneTerm : FewestChanges oneTerm 1 :=\n"
    ],
    "M9_added_count_oneTerm": [
        "      addedCount cleared = -1 ∧ addedCount oneTerm = -2 ∧\n",
        "      addedCount cleared = -1 ∧ addedCount oneTerm = -1 ∧\n"
    ],
    "M10_merged_needs_three": [
        "    (hx : ¬ HasXrx t) : 2 ≤ n := by\n",
        "    (hx : ¬ HasXrx t) : 3 ≤ n := by\n"
    ],
    "M11_remove_first_wrong_loop": [
        "    ((s.remove (u, v)).remove (v, u)).identify u v = (s.identify u v).remove (u, u) := by\n",
        "    ((s.remove (u, v)).remove (v, u)).identify u v = (s.identify u v).remove (v, v) := by\n"
    ],
    "M12_measures_agree": [
        "      addedCount oneTerm < addedCount cleared :=\n",
        "      addedCount cleared < addedCount oneTerm :=\n"
    ],
    "M13_step_cost_without_slack": [
        "    costB s' ≤ costB s + 1 := by\n  show s'.size + 2 * lostB s' ≤ s.size + 2 * lostB s + 1\n",
        "    costB s' ≤ costB s := by\n  show s'.size + 2 * lostB s' ≤ s.size + 2 * lostB s\n"
    ],
    "M14_identity_renaming_makes_a_loop": [
        "    LoopFree givenA ∧ HasXrx (rename (fun _ => 0) givenA) ∧\n",
        "    LoopFree givenA ∧ HasXrx (rename (fun x => x) givenA) ∧\n"
    ],
    "M15_renamed_step_m1_read_as_m2": [
        "    (st : Step17 s t) : (st.renamed hπ).ObstructedM1 ↔ st.ObstructedM1 := by\n",
        "    (st : Step17 s t) : (st.renamed hπ).ObstructedM1 ↔ st.ObstructedM2 := by\n"
    ],
    "M16_dedup_gives_back_the_listing": [
        "theorem dedup_idem (l : List (Nat × Nat)) : dedup (dedup l) = dedup l :=\n",
        "theorem dedup_idem (l : List (Nat × Nat)) : dedup (dedup l) = l :=\n"
    ],
    "M17_reordered_listing_is_the_same_listing": [
        "def clearedRev : St := ⟨[1, 0], [], 0, 1⟩\n",
        "def clearedRev : St := ⟨[0, 1], [], 0, 1⟩\n"
    ],
    "M18_performed_route_in_one_change": [
        "      ReachAll givenA oneTerm 2 ∧ Reach17 givenA oneTerm 2 :=\n",
        "      ReachAll givenA oneTerm 1 ∧ Reach17 givenA oneTerm 2 :=\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ObstructionReadingsMutationTests(unittest.TestCase):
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
            path = tmp / "ObstructionReadingsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
