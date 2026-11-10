"""Statement mutations of Regime4Uncollapse that must fail to compile.

Each mutation changes one theorem statement, one definition or one fixture so that a stated
fact becomes false. A mutation that still compiles means the module did not carry the content it
claims. Gated like the other real-Lean mutation tests. The module imports Regime4Renaming (and
through it MinimalSeparation), so the mutants compile with plain `lean` against the built
library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/Regime4Uncollapse.lean"

MUTATIONS = {
    "M1_wf_range_clause_off_by_one": [
        "(∀ p ∈ r.insts, ∀ x ∈ p.2, x < r.data)\n",
        "(∀ p ∈ r.insts, ∀ x ∈ p.2, x ≤ r.data)\n"
    ],
    "M2_exact_criterion_drops_newness": [
        "    ¬ collapsed4 s d d' ↔\n"
        "      ∃ f args, it = .newInst f args ∧ (f, args) ∉ r.insts ∧ (d ∈ args ∨ d' ∈ args) := by\n",
        "    ¬ collapsed4 s d d' ↔\n"
        "      ∃ f args, it = .newInst f args ∧ (d ∈ args ∨ d' ∈ args) := by\n"
    ],
    "M3_exact_criterion_drops_distinct_pair": [
        "    (hs : applyItem4 r it = some s) (hne : d ≠ d') (h : collapsed4 r d d') :\n"
        "    ¬ collapsed4 s d d' ↔\n",
        "    (hs : applyItem4 r it = some s) (h : collapsed4 r d d') :\n"
        "    ¬ collapsed4 s d d' ↔\n"
    ],
    "M4_range_fixture_inside_range": [
        "def rangeBad : Regime4 := ⟨1, [2], [(0, [0, 1])], []⟩\n",
        "def rangeBad : Regime4 := ⟨2, [2], [(0, [0, 1])], []⟩\n"
    ],
    "M5_delta_fixture_second_instance_repeated": [
        "      applyDelta4 unmarked [.newInst 0 [0], .newInst 0 [1]] = some bothMarked ∧\n",
        "      applyDelta4 unmarked [.newInst 0 [0], .newInst 0 [0]] = some bothMarked ∧\n"
    ],
    "M6_genesis_floor_three": [
        "    (hsep : separable4 s i j) : 2 ≤ δ.length :=\n",
        "    (hsep : separable4 s i j) : 3 ≤ δ.length :=\n"
    ],
    "M7_genesis_attained_wrong_instance": [
        "validResponse4 R2L4 0 1 [.newForm 1, .newInst 0 [0]] :=\n",
        "validResponse4 R2L4 0 1 [.newForm 1, .newInst 0 [1]] :=\n"
    ],
    "M8_floor_needs_no_form_flipped": [
        "    R2L4.insts = [] ∧ ({ R2L4 with forms := [1] } : Regime4).forms ≠ [] ∧\n",
        "    R2L4.insts = [] ∧ ({ R2L4 with forms := [1] } : Regime4).forms = [] ∧\n"
    ],
    "M9_family_criterion_wrong_side": [
        "    (hS : collapsedIn4 S d d') : ¬ collapsedIn4 (r' :: S) d d' ↔ separable4 r' d d' := by\n",
        "    (hS : collapsedIn4 S d d') : ¬ collapsedIn4 (r' :: S) d d' ↔ collapsed4 r' d d' := by\n"
    ],
    "M10_family_index_dependence_collapsed": [
        "      collapsed4 markB (swapRen01.f 1) (swapRen01.f 2) ∧ ¬ collapsedIn4 [markA, markB] 1 2 := by\n",
        "      collapsed4 markB (swapRen01.f 1) (swapRen01.f 2) ∧ collapsedIn4 [markA, markB] 1 2 := by\n"
    ],
    "M11_requirement_fixture_valid": [
        "      ¬ validResponse4 U0_4 1 2 [.newDatum, .newInst 0 [1]] := by\n",
        "      validResponse4 U0_4 1 2 [.newDatum, .newInst 0 [1]] := by\n"
    ],
    "M12_target_lemma_wrong_pair": [
        "    (happ : applyDelta4 r δ = some s) (hc : collapsed4 s i j) : ¬ validResponse4 r i j δ := by\n",
        "    (happ : applyDelta4 r δ = some s) (hc : collapsed4 s i (j + 1)) : ¬ validResponse4 r i j δ := by\n"
    ],
    "M13_unadmitted_audit_admitted_datum": [
        "    ¬ 99 < U0_4.data ∧ separable4 U0_4 0 99 ∧ Wf4 U0_4 ∧ collapsed4 U0_4 98 99 :=\n",
        "    ¬ 99 < U0_4.data ∧ separable4 U0_4 0 99 ∧ Wf4 U0_4 ∧ collapsed4 U0_4 0 99 :=\n"
    ],
    "M14_one_instance_only_first_datum": [
        "    {d d' : Nat} (hi : r.insts = []) (hs : applyItem4 r (.newInst f args) = some s)\n"
        "    (hne : d ≠ d') : separable4 s d d' ↔ d ∈ args ∨ d' ∈ args := by\n",
        "    {d d' : Nat} (hi : r.insts = []) (hs : applyItem4 r (.newInst f args) = some s)\n"
        "    (hne : d ≠ d') : separable4 s d d' ↔ d ∈ args := by\n"
    ],
    "M15_form_fixture_wrong_result": [
        "      applyItem4 formBad (.newForm 1) = some ⟨1, [1, 1], [(1, [0])], []⟩ ∧\n",
        "      applyItem4 formBad (.newForm 1) = some ⟨1, [1, 2], [(1, [0])], []⟩ ∧\n"
    ],
    "M16_mention_fixture_instance_absent": [
        "    Wf4 bothMarked ∧ collapsed4 bothMarked 0 1 ∧ (0, [0]) ∈ bothMarked.insts ∧\n",
        "    Wf4 bothMarked ∧ collapsed4 bothMarked 0 1 ∧ (0, [2]) ∈ bothMarked.insts ∧\n"
    ],
    "M17_delta_necessity_drops_wf": [
        "    ∀ (δ : List Item4) {r s : Regime4}, Wf4 r → applyDelta4 r δ = some s → collapsed4 r d d' →\n"
        "      (∀ it ∈ δ, ¬ ∃ f args, it = .newInst f args ∧ (d ∈ args ∨ d' ∈ args)) →\n",
        "    ∀ (δ : List Item4) {r s : Regime4}, applyDelta4 r δ = some s → collapsed4 r d d' →\n"
        "      (∀ it ∈ δ, ¬ ∃ f args, it = .newInst f args ∧ (d ∈ args ∨ d' ∈ args)) →\n"
    ],
    "M19_recollapse_other_pair": [
        "      collapsed4 U0both4 0 1 := by\n",
        "      collapsed4 U0both4 0 2 := by\n"
    ],
    "M20_family_repaired_identity_map": [
        "theorem family_index_repaired : collapsedInR4 [(markA, id), (markB, swapRen01.f)] 1 2 := by\n",
        "theorem family_index_repaired : collapsedInR4 [(markA, id), (markB, id)] 1 2 := by\n"
    ],
    "M21_distinct_fixture_negated": [
        "      (∃ s, applyItem4 unmarked (.newInst 0 [0]) = some s ∧ collapsed4 s 0 0) ∧\n",
        "      (∃ s, applyItem4 unmarked (.newInst 0 [0]) = some s ∧ ¬ collapsed4 s 0 0) ∧\n"
    ],
    "M22_rename_cons_wrong_map": [
        "    collapsedInR4 ((mapData4 σ.f r, σ.f ∘ ρ) :: S) d d' := by\n",
        "    collapsedInR4 ((mapData4 σ.f r, ρ) :: S) d d' := by\n"
    ],
    "M18_no_instance_fixture_length": [
        "      ([Item4.newForm 1] : List Item4).length < 2 :=\n",
        "      ([Item4.newForm 1] : List Item4).length < 1 :=\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class Regime4UncollapseMutationTests(unittest.TestCase):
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
            path = tmp / "Regime4UncollapseMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
