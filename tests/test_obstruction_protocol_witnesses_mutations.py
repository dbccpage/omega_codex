"""Statement mutations of ObstructionProtocolWitnesses that must fail to compile.

Each mutation changes one constructor of a specified step relation, one definition, one
fixture or one theorem statement so that the mathematics becomes false: what a refusal
remembers, when a remembered change is performed, the number of attempts, the delay bound,
the guard of an addition, the bypass witness, or a sequence length. A mutation that still
compiles means the theorem did not carry the content it claims.
Gated like the other real-Lean mutation tests. The module imports
WitnessedDifference.ObstructionReadings and WitnessedDifference.PairExcessCost, so the
library build must exist under .lake/build/lib/lean; the mutants are compiled with plain
`lean`.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ObstructionProtocolWitnesses.lean"

MUTATIONS = {
    "M1_refusal_not_remembered": [
        "      StepRM rs ⟨rs.st, c :: rs.refused⟩\n",
        "      StepRM rs ⟨rs.st, rs.refused⟩\n"
    ],
    "M2_override_without_memory": [
        "  | override (c : Change) (hin : c ∈ rs.refused) : StepRM rs ⟨perform rs.st c, []⟩\n",
        "  | override (c : Change) (hin : c ∉ rs.refused) : StepRM rs ⟨perform rs.st c, []⟩\n"
    ],
    "M3_written_form_swaps_the_identified_terms": [
        "  | .identify u v _ _ _ => .identify u v\n",
        "  | .identify u v _ _ _ => .identify v u\n"
    ],
    "M4_obstructed_change_keeps_loop_freeness": [
        "    (hu : ¬ Obstructed s c) : LoopFree (perform s c) := by\n",
        "    (hu : Obstructed s c) : LoopFree (perform s c) := by\n"
    ],
    "M5_loop_in_one_attempt": [
        "      ReachRM rootA ⟨oneLoop, []⟩ 2 ∧ HasXrx oneLoop := by\n",
        "      ReachRM rootA ⟨oneLoop, []⟩ 1 ∧ HasXrx oneLoop := by\n"
    ],
    "M6_lower_bound_three_attempts": [
        "      (∀ rs' n, ReachRM rootA rs' n → HasXrx rs'.st → 2 ≤ n) ∧\n",
        "      (∀ rs' n, ReachRM rootA rs' n → HasXrx rs'.st → 3 ≤ n) ∧\n"
    ],
    "M7_refusal_memory_costs_no_extra_attempt": [
        "    ∃ k, k ≤ 2 * n ∧ ReachRM ⟨s, []⟩ ⟨t, []⟩ k := by\n",
        "    ∃ k, k ≤ n ∧ ReachRM ⟨s, []⟩ ⟨t, []⟩ k := by\n"
    ],
    "M8_loop_entered_by_a_change_not_on_the_list": [
        "    ∃ c, c ∈ rs.refused ∧ rs' = ⟨perform rs.st c, []⟩ := by\n",
        "    ∃ c, c ∉ rs.refused ∧ rs' = ⟨perform rs.st c, []⟩ := by\n"
    ],
    "M9_guard_looks_at_the_same_relation": [
        "      (hg : a.partner ∉ G.A) : StepG G (G.add a)\n",
        "      (hg : a ∉ G.A) : StepG G (G.add a)\n"
    ],
    "M10_addition_keeps_disjoint_under_the_wrong_guard": [
        "theorem add_keeps_disjoint {G : PairExcessCost.St} {a : Atom} (hg : a.partner ∉ G.A)\n",
        "theorem add_keeps_disjoint {G : PairExcessCost.St} {a : Atom} (hg : a ∉ G.A)\n"
    ],
    "M11_overlapping_negated": [
        "def Overlapping (G : PairExcessCost.St) : Prop := ∃ a, a ∈ G.A ∧ a.partner ∈ G.A\n",
        "def Overlapping (G : PairExcessCost.St) : Prop := ∃ a, a ∈ G.A ∧ a.partner ∉ G.A\n"
    ],
    "M12_identification_alternative_degenerate": [
        "    DisjointSupport H ∨ ∃ u v, u < G.n ∧ v < G.n ∧ u ≠ v ∧ H = G.identify u v := by\n",
        "    DisjointSupport H ∨ ∃ u v, u < G.n ∧ v < G.n ∧ u = v ∧ H = G.identify u v := by\n"
    ],
    "M13_sPre_already_overlapping": [
        "def sPre : PairExcessCost.St := ⟨2, [⟨.s, 0, 0⟩, ⟨.r, 1, 1⟩]⟩\n",
        "def sPre : PairExcessCost.St := ⟨2, [⟨.s, 0, 0⟩, ⟨.r, 0, 0⟩]⟩\n"
    ],
    "M14_overlap_in_four_guarded_changes": [
        "    ReachG PairExcessCost.empty pairState 5 ∧\n",
        "    ReachG PairExcessCost.empty pairState 4 ∧\n"
    ],
    "M15_adding_a_fresh_term_is_not_a_change": [
        "    StepRM rootA ⟨givenA.addTerm 0, []⟩ ∧ ∀ n, ¬ ReachAll givenA (givenA.addTerm 0) n :=\n",
        "    StepRM rootA ⟨givenA.addTerm 0, []⟩ ∧ ∀ n, ¬ ReachAll givenA (givenA.addTerm 2) n :=\n"
    ],
    "M16_refused_step_does_not_extend_the_record": [
        "    StepRM ⟨s, R⟩ ⟨s, c :: R⟩ ∧ StepRM ⟨s, c :: R⟩ ⟨perform s c, []⟩ ∧\n",
        "    StepRM ⟨s, R⟩ ⟨s, R⟩ ∧ StepRM ⟨s, c :: R⟩ ⟨perform s c, []⟩ ∧\n"
    ],
    "M17_refused_step_without_the_not_on_list_condition": [
        "    StepRM ⟨s, R⟩ ⟨s, c :: R⟩ ↔ (Obstructed s c ∧ c ∉ R) := by\n",
        "    StepRM ⟨s, R⟩ ⟨s, c :: R⟩ ↔ Obstructed s c := by\n"
    ],
    "M18_idle_attempt_enters_the_loop": [
        "theorem idle_attempt : StepRM rootA rootA :=\n",
        "theorem idle_attempt : StepRM rootA ⟨oneLoop, []⟩ :=\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ObstructionProtocolWitnessesMutationTests(unittest.TestCase):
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
            path = tmp / "ObstructionProtocolWitnessesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
