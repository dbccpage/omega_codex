"""Statement mutations of Computation.WordRewriting that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false or loses a hypothesis it needs. A mutation that still
compiles means the theorem did not carry the content it claims. Gated like the other
real-Lean mutation tests. The module imports Computation.Rewriting, resolved through
LEAN_PATH, so the library build must exist first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/WordRewriting.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_canonical_regime_one_form_short": [
        "  ⟨n, List.replicate (n - 1) 1, (List.range (n - 1)).map (fun i => (i, [i])), [], []⟩",
        "  ⟨n, List.replicate (n - 2) 1, (List.range (n - 2)).map (fun i => (i, [i])), [], []⟩"
    ],
    "M2_collapse_fixture_given_a_form": [
        "theorem two_data_without_forms_collapsed : Collapsed ⟨2, [], [], [], []⟩ 0 1 := by",
        "theorem two_data_without_forms_collapsed : Collapsed ⟨2, [1], [(0, [0])], [], []⟩ 0 1 := by"
    ],
    "M3_of_map_drops_injectivity": [
        "theorem Reach.of_map {f : α → β} (hf : Function.Injective f) {R : List α → List α → Prop}",
        "theorem Reach.of_map {f : α → β} {R : List α → List α → Prop}"
    ],
    "M4_one_hole_becomes_two": [
        "theorem oneHole_iff_split (c : GCtx α) : holes c = 1 ↔ ∃ u v : List α, c = ofSplit u v := by",
        "theorem oneHole_iff_split (c : GCtx α) : holes c = 2 ↔ ∃ u v : List α, c = ofSplit u v := by"
    ],
    "M5_word_count_off_by_one": [
        "    (wordsLE letters n).length = powSum letters.length n := by",
        "    (wordsLE letters n).length = powSum letters.length (n + 1) := by"
    ],
    "M6_search_fuel_zero": [
        "  layer (succB RL L) (wordsLE letters L).length a",
        "  layer (succB RL L) 0 a"
    ],
    "M7_decision_drops_complete_alphabet": [
        "theorem mem_reachSet {letters : List α} (hall : ∀ x, x ∈ letters)\n",
        "theorem mem_reachSet {letters : List α}\n"
    ],
    "M8_closed_drops_start_guard": [
        "  a.length ≤ L ∧ ∀ w, w ∈ reachSet letters RL L a → ∀ w', w' ∈ succList RL w → w'.length ≤ L",
        "  ∀ w, w ∈ reachSet letters RL L a → ∀ w', w' ∈ succList RL w → w'.length ≤ L"
    ],
    "M9_bounded_successor_loose_bound": [
        "  if w.length ≤ L then (succList RL w).filter (fun x => decide (x.length ≤ L)) else []",
        "  if w.length ≤ L then (succList RL w).filter (fun x => decide (x.length ≤ L + 1)) else []"
    ],
    "M10_verdict_closed_reports_reachable": [
        "  else if closedB letters RL L a then .unreachable",
        "  else if closedB letters RL L a then .reachable"
    ],
    "M11_unbounded_regime_closed": [
        "    (L : Nat) : ¬ Closed letters RL L a := by",
        "    (L : Nat) : Closed letters RL L a := by"
    ],
    "M12_exists_bound_below_start": [
        "    (h : Reach (inRules RL) a b) : ∃ L, a.length ≤ L ∧ ReachB RL L a b := by",
        "    (h : Reach (inRules RL) a b) : ∃ L, L < a.length ∧ ReachB RL L a b := by"
    ],
    "M13_admit_datum_adds_two": [
        "  | .admitDatum => some { r with data := r.data + 1 }",
        "  | .admitDatum => some { r with data := r.data + 2 }"
    ],
    "M14_supply_births_not_strict": [
        "    (hb : ∀ n, d n < b n) : ∀ n, s 0 + n ≤ s n := by",
        "    (hb : ∀ n, d n ≤ b n) : ∀ n, s 0 + n ≤ s n := by"
    ],
    "M15_supply_step_drops_discharge_bound": [
        "theorem supply_step_exact {s d b : Nat} (hd : d ≤ s) (hb : d ≤ b)",
        "theorem supply_step_exact {s d b : Nat} (hb : d ≤ b)"
    ],
    "M16_succList_misses_rule_tail": [
        "      some (w.take i ++ p.2 ++ (w.drop i).drop p.1.length)",
        "      some (w.take i ++ p.2 ++ (w.drop i).drop (p.1.length + 1))"
    ],
    "M17_succB_drops_source_length_guard": [
        "  if w.length ≤ L then (succList RL w).filter (fun x => decide (x.length ≤ L)) else []",
        "  (succList RL w).filter (fun x => decide (x.length ≤ L))"
    ],
    "M18_closedB_drops_start_guard": [
        "  decide (a.length ≤ L) &&\n",
        "  true &&\n"
    ],
    "M19_shrink_fixture_reports_reachable": [
        "    verdict boolLetters shrinkRules 1 [true, true] [false] = .boundExceeded ∧",
        "    verdict boolLetters shrinkRules 1 [true, true] [false] = .reachable ∧"
    ],
    "M20_bound_exceeded_drops_long_start": [
        "    L < a.length ∨ ∃ w, w ∈ reachSet letters RL L a ∧ ReachB RL L a w ∧",
        "    ∃ w, w ∈ reachSet letters RL L a ∧ ReachB RL L a w ∧"
    ],
    "M21_canonical_history_extra_form": [
        "  List.replicate n .admitDatum ++ List.replicate (n - 1) (.admitForm 1) ++ diagEvents (n - 1)",
        "  List.replicate n .admitDatum ++ List.replicate n (.admitForm 1) ++ diagEvents (n - 1)"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class WordRewritingMutationTests(unittest.TestCase):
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
            path = tmp / "WordRewritingMutant.lean"
            path.write_text(text, encoding="utf-8")
            try:
                return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                      capture_output=True, text=True, encoding="utf-8",
                                      timeout=MUTATION_TIMEOUT)
            except subprocess.TimeoutExpired:
                # A timeout is INCONCLUSIVE: it fails the test and is never counted as a killed mutant.
                raise AssertionError(f"INCONCLUSIVE: Lean did not finish within {MUTATION_TIMEOUT} s")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
