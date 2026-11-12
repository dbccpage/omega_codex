"""Statement mutations of LeibnizianGraph that must fail to compile.

Each mutation changes a definition, a hypothesis or a theorem statement so that a statement
of the module becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. The unmutated source is compiled first as a control: without it a
broken build would reject every mutant. Gated like the other real-Lean mutation tests. The
module imports nothing, so no library build is needed.

Variants that are deliberately absent because the changed statement is still true or is not
known to be false:
- dropping `Connected` from asymmetric_leibnizian. The finite check finds no graph on up to
  6 vertices, connected or not, where "told apart" and "no symmetry" disagree, and a written
  argument (extend a marked isomorphism of two parts by the identity or by the swap) says
  the statement holds for every finite graph. The proof here uses connectedness; the
  statement without it is owed, not false;
- replacing `right` of IsAut by a second copy of `left`: on a finite set a map with a left
  inverse has a right inverse, so the changed definition names the same maps;
- any statement about the behavioural quotient of DER-39: this module does not state one.

Two kinds of evidence. A nonzero return code shows only that the mutant does not compile.
For the mutants in WITNESSES the test also shows that the mutated statement elaborates and
is false: it appends one `example : False` that applies the mutated theorem itself to a
concrete counterexample. The test then requires every error of the mutant to lie before
the appended block. The other mutants change a definition inside longer statements; for
them the evidence is the failed compile only.
"""
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/LeibnizianGraph.lean"

MUTATIONS = {
    "M1_isomorphism_gives_symmetry_without_covering": [
        "    (hi : Covers G m i) (hj : Covers G m j) (h : NbhdIso G m i j) :\n",
        "    (h : NbhdIso G m i j) :\n"
    ],
    "M2_isomorphism_ignores_the_mark": [
        "  mark : f i = j\n",
        "  mark : f i = f i\n"
    ],
    "M3_variety_strictly_below_n": [
        "    (harm (List.ofFn r)).1 ≤ n * (harm (List.ofFn r)).2 ∧ 1 ≤ (harm (List.ofFn r)).2 := by\n",
        "    (harm (List.ofFn r)).1 < n * (harm (List.ofFn r)).2 ∧ 1 ≤ (harm (List.ofFn r)).2 := by\n"
    ],
    "M4_sum_of_reciprocals_keeps_denominator_one": [
        "  | r :: rs => ((harm rs).1 * r + (harm rs).2, (harm rs).2 * r)\n",
        "  | r :: rs => ((harm rs).1 * r + (harm rs).2, (harm rs).2)\n"
    ],
    "M5_told_apart_at_every_step": [
        "def Leibnizian (G : Graph n) : Prop := ∀ i j, i ≠ j → ∃ m, ¬ NbhdIso G m i j\n",
        "def Leibnizian (G : Graph n) : Prop := ∀ i j, i ≠ j → ∀ m, ¬ NbhdIso G m i j\n"
    ],
    "M6_within_means_exactly_m_steps": [
        "  | m + 1, i, v => Within G m i v ∨ ∃ u, Within G m i u ∧ G.adj u v = true\n",
        "  | m + 1, i, v => ∃ u, Within G m i u ∧ G.adj u v = true\n"
    ],
    "M7_indifference_without_minimality": [
        "  ¬ NbhdIso G k i j ∧ ∀ m, m < k → NbhdIso G m i j\n",
        "  ¬ NbhdIso G k i j ∧ ∀ m, k < m → NbhdIso G m i j\n"
    ],
    "M8_connected_means_one_step": [
        "theorem connected_covers {G : Graph n} (hc : Connected G) : ∃ d, ∀ a, Covers G d a := by\n",
        "theorem connected_covers {G : Graph n} (hc : Connected G) : ∀ a, Covers G 1 a := by\n"
    ],
    "M9_indifference_at_least_two": [
        "theorem isK_pos {G : Graph n} {i j : Fin n} {k : Nat} (h : IsK G i j k) : 1 ≤ k := by\n",
        "theorem isK_pos {G : Graph n} {i j : Fin n} {k : Nat} (h : IsK G i j k) : 2 ≤ k := by\n"
    ],
    # Review of 2026-11-12: the absolute indifference without the clause that every other
    # vertex has a relative indifference. The path 0 - 1 - 2 then gives the end 0 the value 1.
    "M10_absolute_indifference_without_totality": [
        "  (∀ j, j ≠ i → ∃ k, IsK G i j k) ∧ (∃ j, j ≠ i ∧ IsK G i j r) ∧\n",
        "  (∃ j, j ≠ i ∧ IsK G i j r) ∧\n"
    ],
    "M11_absolute_indifference_on_one_vertex": [
        "theorem leibnizian_isR {G : Graph n} (hL : Leibnizian G) (hn : 2 ≤ n) (i : Fin n) :\n",
        "theorem leibnizian_isR {G : Graph n} (hL : Leibnizian G) (i : Fin n) :\n"
    ],
    "M12_no_map_from_the_empty_set": [
        "  | 0 => [fun a => absurd a.isLt (Nat.not_lt_zero _)]\n",
        "  | 0 => []\n"
    ],
}

# The graphs with no vertices and with one vertex, used by the counterexamples. The path
# 0 - 1 - 2 (path3) is defined in the module itself.
WITNESS_HEADER = """
-- witness block
namespace WitnessedDifference.LeibnizianGraph
def single1 : Graph 1 where
  adj _ _ := false
  symm _ _ := rfl
  irrefl _ := rfl
def empty0 : Graph 0 where
  adj a _ := a.elim0
  symm a := a.elim0
  irrefl a := a.elim0
"""

# Counterexamples, checked inside the mutant against the mutated theorem itself.
WITNESSES = {
    # Zero-step neighbourhoods of the end and the middle of the path are isomorphic, but a
    # symmetry sending the end 0 to the middle 1 must send 2 to a vertex not joined to 1,
    # which is 1 again, so two vertices would share an image.
    "M1_isomorphism_gives_symmetry_without_covering":
        "match nbhdIso_gives_aut (nbhdIso_zero path3 0 1) with\n"
        "  | ⟨σ, τ, h, e⟩ =>\n"
        "    have far : ∀ x : Fin 3, path3.adj 1 x = false → x = 1 := by decide\n"
        "    have a02 : path3.adj (σ 0) (σ 2) = false := h.adj 0 2\n"
        "    have e2 : σ 2 = 1 := far (σ 2) (e ▸ a02)\n"
        "    have t : τ (σ 2) = τ (σ 0) := by rw [e2, e]\n"
        "    absurd ((h.left 2).symm.trans (t.trans (h.left 0))) (by decide)",
    "M3_variety_strictly_below_n":
        "absurd (variety_le (G := empty0) (fun i => i.elim0) (fun i => i.elim0)).1 (by decide)",
    "M4_sum_of_reciprocals_keeps_denominator_one":
        "absurd (harm_le [2, 2] (by decide)).1 (by decide)",
    # Without totality the end 0 of the path would have absolute indifference 1: the only
    # relative indifference it has is K_01 = 1, since 0 and 2 are never told apart.
    "M10_absolute_indifference_without_totality":
        "(path3_end_no_R 1).1 ⟨⟨1, by decide, path3_K01⟩, fun j k hj hk => by\n"
        "    have cases2 : ∀ j : Fin 3, j ≠ 0 → j = 1 ∨ j = 2 := by decide\n"
        "    cases cases2 j hj with\n"
        "    | inl e => rw [e] at hk; exact Nat.le_of_eq (isK_unique hk path3_K01)\n"
        "    | inr e => rw [e] at hk; exact absurd (path3_ends_iso k).1 hk.1⟩",
    # One vertex: every pair is told apart, vacuously, but there is no other vertex.
    "M11_absolute_indifference_on_one_vertex":
        "(leibnizian_isR (G := single1) (fun i j h => absurd (Fin.ext (by omega)) h) 0).elim\n"
        "    fun _ h => h.2.1.elim fun j hj => hj.1 (Fin.ext (by omega))",
}

ERROR_LINE = re.compile(r"LeibnizianGraphMutant\.lean:(\d+):\d+: error")


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class LeibnizianGraphMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_witness_block_compiles_on_the_original(self):
        """The two example graphs are well formed; only the witness terms may fail."""
        result = self._compile(self.original + WITNESS_HEADER +
                               "end WitnessedDifference.LeibnizianGraph\n")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                result = self._compile(self.original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def test_witness_labels_name_mutations(self):
        self.assertTrue(set(WITNESSES) <= set(MUTATIONS), set(WITNESSES) - set(MUTATIONS))

    def test_witnessed_mutants_are_false_statements(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                old, new = MUTATIONS[label]
                mutant = self.original.replace(old, new, 1)
                block_start = mutant.count("\n") + 2
                text = (mutant + WITNESS_HEADER + "example : False :=\n  " + term +
                        "\nend WitnessedDifference.LeibnizianGraph\n")
                result = self._compile(text)
                out = result.stdout + result.stderr
                lines = [int(n) for n in ERROR_LINE.findall(out)]
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                self.assertTrue(lines, label + ": no located error\n" + out)
                self.assertLess(max(lines), block_start,
                                label + ": the witness does not refute the mutated "
                                "statement (inconclusive)\n" + out)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "LeibnizianGraphMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
