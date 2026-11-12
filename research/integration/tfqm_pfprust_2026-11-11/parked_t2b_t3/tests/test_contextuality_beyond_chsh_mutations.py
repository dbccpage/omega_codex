"""Statement mutations of ContextualityBeyondChsh that must fail to compile.

Each mutation changes a hypothesis, a statement or a fixture value so that the statement
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. Gated like the other real-Lean mutation tests (OMEGA_TEST_LEAN_MUTATIONS=1). Each
copy is compiled with `lake env lean`, so the module need not be a build root.

To keep the run short, each mutant is compiled on a copy of the module cut after the
declaration where the first error must land; the unmutated module with all refutations
appended is compiled once in full.

Every mutation names the declaration where the first compile error must land, and how its
falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with a
  counterexample; all refutations are appended to the unmutated module and must compile with
  no `sorry`.
"""
from concurrent.futures import ThreadPoolExecutor
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ContextualityBeyondChsh.lean"
END = "end WitnessedDifference.ContextualityBeyondChsh"
SECTION = "/-! ### "

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_frechet_drops_nonnegativity": (
        "    (hw : ∀ i, i < n → ∀ j, j < m → 0 ≤ w i j)\n    (hrow",
        "    (hrow",
        "frechet_bounds", "refute"),
    "M2_ncf_one_drops_context": (
        "(S : Scenario cells gs ctxs inc e D)\n    {C0 : List Nat} (hC0 : C0 ∈ ctxs) :",
        "(S : Scenario cells gs ctxs inc e D) :",
        "ncf_one_iff_global_section", "refute"),
    "M3_support_packing_nonstrict": (
        "Feasible cells gs inc e k b ∧ 0 < sumL b gs := by",
        "Feasible cells gs inc e k b ∧ 0 ≤ sumL b gs := by",
        "support_iff_positive_packing", "refute"),
    "M4_descent_drops_local_support": (
        "(hcomp : Compatible member sections)\n    (hsupp : ∀ i, supp i (sections i)) :",
        "(hcomp : Compatible member sections) :",
        "maximal_cover_descent", "refute"),
    "M5_arc_gluing_count": (
        "(gluings f).length == 1).length = 2",
        "(gluings f).length == 1).length = 3",
        "arc_cover_counts", "decide"),
    "M6_holonomy_odd_reading": (
        "ParitySupported l q) ↔ xorAll l = false := by",
        "ParitySupported l q) ↔ xorAll l = true := by",
        "joint_measure_iff_even_holonomy", "refute"),
    "M7_divisor_drops_count": (
        "(hdeg : ∀ r, d ∣ degree cs r) (hN : ¬ d ∣ cs.length) :",
        "(hdeg : ∀ r, d ∣ degree cs r) :",
        "divisor_context_obstruction", "refute"),
    "M8_triples_gcd_wrong": (
        "degGcd gcdTriples [0, 1, 2, 3] = 3 ∧",
        "degGcd gcdTriples [0, 1, 2, 3] = 1 ∧",
        "triples_gcd_obstruction", "decide"),
    "M9_mermin_last_sign_flipped": (
        "some false, some true] := by decide",
        "some false, some false] := by decide",
        "mermin_signs", "decide"),
    "M10_noisy_quarter_optimum_raised": (
        "BellPackingOptimum noisyQuarter 8 := by",
        "BellPackingOptimum noisyQuarter 9 := by",
        "noisyQuarter_packing_optimum", "refute"),
    "M11_separator_strict": (
        "(Lo p 0 ≤ Hi p 1 ∧ Lo p 1 ≤ Hi p 0) ↔ FacetsHold p D := by",
        "(Lo p 0 < Hi p 1 ∧ Lo p 1 < Hi p 0) ↔ FacetsHold p D := by",
        "separator_iff_facets", "refute"),
    "M12_facet_list_drops_chsh": (
        "def facetMasks : List Nat := [1, 2, 4, 7, 8, 11, 13, 14]",
        "def facetMasks : List Nat := [1, 2, 4, 7, 11, 13, 14]",
        "facetMasks_odd_parity", "decide"),
    "M13_fine_converse_drops_pair_data": (
        "theorem fine_converse (p : Nat → Int) (D : Int) (h : IsPairData p D) :",
        "theorem fine_converse (p : Nat → Int) (D : Int) :",
        "fine_converse", "refute"),
    "M14_joint_law_signed": (
        "∃ k : Int, 0 < k ∧ ∃ W : Nat → Int, (∀ m, m < 16 → 0 ≤ W m) ∧ ∀ i, i < 16 → proj W i = k * p i",
        "∃ k : Int, 0 < k ∧ ∃ W : Nat → Int, ∀ i, i < 16 → proj W i = k * p i",
        "facets_of_jointExt", "refute"),
    "M15_joint_law_zero_scale": (
        "∃ k : Int, 0 < k ∧ ∃ W : Nat → Int, (∀ m, m < 16 → 0 ≤ W m) ∧ ∀ i, i < 16 → proj W i = k * p i",
        "∃ k : Int, 0 ≤ k ∧ ∃ W : Nat → Int, (∀ m, m < 16 → 0 ≤ W m) ∧ ∀ i, i < 16 → proj W i = k * p i",
        "facets_of_jointExt", "refute"),
    "M16_support_packing_drops_scenario": (
        "theorem support_iff_positive_packing {cells gs ctxs inc e D}\n    (S : Scenario cells gs ctxs inc e D) :",
        "theorem support_iff_positive_packing {cells gs : List Nat} {inc : Nat → Nat → Int}\n    {e : Nat → Int} :",
        "support_iff_positive_packing", "refute"),
    "M17_gcd_drops_cover": (
        "    (hcov : ∀ x, x ∈ cs.flatten → x ∈ R) (hN",
        "    (hN",
        "gcd_context_obstruction", "refute"),
    "M18_descent_drops_covers": (
        "(owner : Point → Context) (covers : ∀ x, member (owner x) x)",
        "(owner : Point → Context)",
        "maximal_cover_descent", "refute"),
    "M19_holonomy_drops_positive_mass": (
        "0 < mass q ∧ ParitySupported l q) ↔",
        "ParitySupported l q) ↔",
        "joint_measure_iff_even_holonomy", "refute"),
    "M20_frechet_drops_total": (
        "    (hD : sumL pa (List.range n) = D) (i j : Nat)",
        "    (i j : Nat)",
        "frechet_bounds", "refute"),
    "M21_upper_cap_max": (
        "def hi (p : Nat → Int) (y b : Nat) : Int := min (capU p y b) (capV p y b)",
        "def hi (p : Nat → Int) (y b : Nat) : Int := max (capU p y b) (capV p y b)",
        "separator_iff_facets", "refute"),
    "M22_mermin_zz_replaced_by_xx": (
        "ofWord [.Z, .Z]]",
        "ofWord [.X, .X]]",
        "mermin_context_commute", "decide"),

}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_frechet_drops_nonnegativity": """
example (H : ∀ (n m : Nat) (w : Nat → Nat → Int) (pa pb : Nat → Int) (D : Int),
    (∀ i, i < n → sumL (fun j => w i j) (List.range m) = pa i) →
    (∀ j, j < m → sumL (fun i => w i j) (List.range n) = pb j) →
    sumL pa (List.range n) = D → ∀ (i j : Nat), i < n → j < m →
    max 0 (pa i + pb j - D) ≤ w i j ∧ w i j ≤ min (pa i) (pb j)) : False := by
  have := (H 2 1 (fun i _ => if i = 0 then 2 else -1) (fun i => if i = 0 then 2 else -1)
    (fun _ => 1) 1 (by decide) (by decide) (by decide) 1 0 (by decide) (by decide)).1
  revert this; decide
""",
    "M2_ncf_one_drops_context": """
example (H : ∀ {cells gs ctxs inc e D} (_S : Scenario cells gs ctxs inc e D),
    (∃ k, 0 < k ∧ ∃ b, Feasible cells gs inc e k b ∧ sumL b gs = k * D) ↔
      ∃ k, 0 < k ∧ ∃ b, GlobalSection cells gs inc e k b) : False := by
  have S : Scenario [] [0] [] (fun _ _ => 0) (fun _ => 0) (-1) :=
    ⟨fun _ _ => Or.inl rfl, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨k, hk, b, ⟨hb, -⟩, hs⟩ := (H S).2 ⟨1, by decide, fun _ => 0, by decide, by decide⟩
  have h0 := hb 0 (by decide)
  simp only [sumL] at hs
  omega
""",
    "M3_support_packing_nonstrict": """
example (H : ∀ {cells gs ctxs inc e D} (_S : Scenario cells gs ctxs inc e D),
    (∃ g, g ∈ gs ∧ Supported cells inc e g) ↔
      ∃ k, 0 < k ∧ ∃ b, Feasible cells gs inc e k b ∧ 0 ≤ sumL b gs) : False :=
  pr_strongly_contextual ((H (bell_scenario prBox 2 pr_is_pair_data)).2
    ⟨1, by decide, fun _ => 0, by unfold Feasible; decide, by decide⟩)
""",
    "M4_descent_drops_local_support": """
example (H : ∀ {Point Context Value : Type} (member : Context → Point → Prop)
    (owner : Point → Context) (_covers : ∀ x, member (owner x) x)
    (supp : Context → (Point → Value) → Prop) (_hloc : LocalSupport member supp)
    (sections : Context → Point → Value) (_hcomp : Compatible member sections),
    ∃ g, (∀ i, supp i g) ∧ Restricts member sections g ∧
      ∀ h, Restricts member sections h → h = g) : False := by
  obtain ⟨g, hg, -⟩ := H (Point := Unit) (Context := Unit) (Value := Bool) (fun _ _ => True) id
    (fun _ => trivial) (fun _ _ => False) (fun _ _ _ _ => Iff.rfl) (fun _ _ => true)
    (fun _ _ _ _ _ => rfl)
  exact hg ()
""",
    "M6_holonomy_odd_reading": """
example (H : ∀ l : List Bool,
    (∃ q : Meas (Nat → Bool), 0 < mass q ∧ ParitySupported l q) ↔ xorAll l = true) : False := by
  have := (H []).1 ⟨[(fun _ => false, 1)], by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  revert this; decide
""",
    "M7_divisor_drops_count": """
example (H : ∀ (cs : List (List Nat)) (d : Nat), (∀ r, d ∣ degree cs r) →
    ¬ ∃ v : Nat → Nat, ∀ c, c ∈ cs → ctxSum v c = 1) : False :=
  H [[0]] 1 (fun r => Nat.one_dvd _) ⟨fun _ => 1, by decide⟩
""",
    "M10_noisy_quarter_optimum_raised": """
example (H : BellPackingOptimum noisyQuarter 9) : False := by
  obtain ⟨⟨b, hb, hv⟩, -⟩ := H
  have := noisyQuarter_packing_optimum.2 1 b hb
  omega
""",
    "M11_separator_strict": """
example (H : ∀ (p : Nat → Int) (D : Int), IsPairData p D →
    ((Lo p 0 < Hi p 1 ∧ Lo p 1 < Hi p 0) ↔ FacetsHold p D)) : False := by
  have hp : IsPairData (fn [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0]) 1 := by
    unfold IsPairData; decide
  have := ((H _ 1 hp).2 (by unfold FacetsHold; decide)).1
  revert this; decide
""",
    "M13_fine_converse_drops_pair_data": """
example (H : ∀ (p : Nat → Int) (D : Int), JointExt p ↔ FacetsHold p D) : False := by
  obtain ⟨k, hk, W, hW, hp⟩ := (H (fun _ => -1) 0).2 (by unfold FacetsHold; decide)
  have h0 := hp 0 (by decide)
  rw [(proj_cells W).1] at h0
  have := hW 0 (by decide); have := hW 2 (by decide); have := hW 8 (by decide)
  have := hW 10 (by decide)
  have h0' : W 0 + W 2 + W 8 + W 10 = -k := by rw [h0]; show k * (-1) = -k; omega
  omega
""",
    "M14_joint_law_signed": """
example (H : ∀ (p : Nat → Int) (D : Int), IsPairData p D →
    (∃ k : Int, 0 < k ∧ ∃ W : Nat → Int, ∀ i, i < 16 → proj W i = k * p i) →
    FacetsHold p D) : False := by
  have hf := H prBox 2 pr_is_pair_data ⟨1, by decide,
    fn [1, -1, 0, 0, -1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], by unfold proj; decide⟩ 8 (by decide)
  revert hf; decide
""",
    "M15_joint_law_zero_scale": """
example (H : ∀ (p : Nat → Int) (D : Int), IsPairData p D →
    (∃ k : Int, 0 ≤ k ∧ ∃ W : Nat → Int, (∀ m, m < 16 → 0 ≤ W m) ∧
      ∀ i, i < 16 → proj W i = k * p i) → FacetsHold p D) : False := by
  have hf := H prBox 2 pr_is_pair_data ⟨0, by decide, fun _ => 0, fun _ _ => Int.le_refl 0,
    by unfold proj; decide⟩ 8 (by decide)
  revert hf; decide
""",
    "M16_support_packing_drops_scenario": """
example (H : ∀ {cells gs : List Nat} {inc : Nat → Nat → Int} {e : Nat → Int},
    (∃ g, g ∈ gs ∧ Supported cells inc e g) ↔
      ∃ k, 0 < k ∧ ∃ b, Feasible cells gs inc e k b ∧ 0 < sumL b gs) : False := by
  obtain ⟨g, hg, hs⟩ := (H (cells := [0]) (gs := [0]) (inc := fun _ _ => -1) (e := fun _ => 0)).2
    ⟨1, by decide, fun _ => 1, by unfold Feasible; decide, by decide⟩
  simp only [List.mem_singleton] at hg
  subst hg
  exact absurd (hs 0 (by decide) (by decide)) (by decide)
""",
    "M17_gcd_drops_cover": """
example (H : ∀ (cs : List (List Nat)) (R : List Nat), cs.length % degGcd cs R ≠ 0 →
    ¬ ∃ v : Nat → Nat, ∀ c, c ∈ cs → ctxSum v c = 1) : False :=
  H [[0]] [] (by decide) ⟨fun _ => 1, by decide⟩
""",
    "M18_descent_drops_covers": """
example (H : ∀ {Point Context Value : Type} (member : Context → Point → Prop)
    (_owner : Point → Context)
    (supp : Context → (Point → Value) → Prop) (_hloc : LocalSupport member supp)
    (sections : Context → Point → Value) (_hcomp : Compatible member sections)
    (_hsupp : ∀ i, supp i (sections i)),
    ∃ g, (∀ i, supp i g) ∧ Restricts member sections g ∧
      ∀ h, Restricts member sections h → h = g) : False := by
  obtain ⟨g, -, -, hu⟩ := H (Point := Unit) (Context := Unit) (Value := Bool) (fun _ _ => False)
    id (fun _ _ => True) (fun _ _ _ _ => Iff.rfl) (fun _ _ => true) (fun _ _ _ h _ => h.elim)
    (fun _ => trivial)
  have h1 := hu (fun _ => true) (fun _ _ h => h.elim)
  have h2 := hu (fun _ => false) (fun _ _ h => h.elim)
  have := congrFun (h1.trans h2.symm) ()
  revert this; decide
""",
    "M19_holonomy_drops_positive_mass": """
example (H : ∀ l : List Bool,
    (∃ q : Meas (Nat → Bool), ParitySupported l q) ↔ xorAll l = false) : False := by
  have := (H [true]).1 ⟨[], fun _ _ _ _ => rfl⟩
  revert this; decide
""",
    "M20_frechet_drops_total": """
example (H : ∀ (n m : Nat) (w : Nat → Nat → Int) (pa pb : Nat → Int) (D : Int),
    (∀ i, i < n → ∀ j, j < m → 0 ≤ w i j) →
    (∀ i, i < n → sumL (fun j => w i j) (List.range m) = pa i) →
    (∀ j, j < m → sumL (fun i => w i j) (List.range n) = pb j) → ∀ (i j : Nat), i < n → j < m →
    max 0 (pa i + pb j - D) ≤ w i j ∧ w i j ≤ min (pa i) (pb j)) : False := by
  have := (H 1 1 (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (-1) (by decide) (by decide)
    (by decide) 0 0 (by decide) (by decide)).1
  revert this; decide
""",
    "M21_upper_cap_max": """
def hiMaxRefutation (p : Nat → Int) (y : Nat) : Int :=
  max (capU p y 0) (capV p y 0) + max (capU p y 1) (capV p y 1)

example (H : ∀ (p : Nat → Int) (D : Int), IsPairData p D →
    ((Lo p 0 ≤ hiMaxRefutation p 1 ∧ Lo p 1 ≤ hiMaxRefutation p 0) ↔ FacetsHold p D)) :
    False := by
  have := (H (prVariant 8) 2 (by unfold IsPairData; decide)).1 (by decide) 8 (by decide)
  revert this; decide
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|macro|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")


def declaration_at(text, line_no):
    """Name of the declaration that contains 1-based line `line_no`."""
    lines = text.splitlines()
    for i in range(min(line_no, len(lines)) - 1, -1, -1):
        m = DECL_START.match(lines[i])
        if m:
            return m.group(1)
    return None


def first_error(output):
    for line in output.splitlines():
        m = ERROR_LINE.search(line)
        if m:
            return int(m.group(1)), line
    return None, None


def cut_after_declaration(text, decl):
    """The text up to the end of the declaration `decl` (the next declaration, docstring or
    section header), closed with the namespace end."""
    lines = text.splitlines()
    start = next(i for i, l in enumerate(lines)
                 if (m := DECL_START.match(l)) and m.group(1) == decl)
    stop = next((i for i in range(start + 1, len(lines))
                 if DECL_START.match(lines[i]) or lines[i].startswith(("/--", "/-!", END))),
                None)
    if stop is None:
        return text
    return "\n".join(lines[:stop]) + "\n\n" + END + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ContextualityBeyondChshMutationTests(unittest.TestCase):
    _with_refutations = None

    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def _original_with_refutations(self):
        cls = type(self)
        if cls._with_refutations is None:
            self.assertEqual(self.original.count(END), 1)
            block = "\n".join(REFUTATIONS.values())
            cls._with_refutations = self._compile(self.original.replace(END, block + "\n" + END, 1))
        return cls._with_refutations

    def test_original_compiles(self):
        # the refutations only add examples at the end, so a clean run covers the original
        result = self._original_with_refutations()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        result = self._original_with_refutations()
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_cut_copy_of_the_original_compiles(self):
        # the cut is sound: the shortest cut used by a mutant compiles unmutated
        result = self._compile(cut_after_declaration(self.original, "frechet_bounds"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: cut_after_declaration(self.original.replace(old, new, 1), decl)
                 for label, (old, new, decl, _kind) in MUTATIONS.items()}
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = dict(zip(texts, pool.map(self._compile, texts.values())))
        for label, result in results.items():
            _old, _new, decl, kind = MUTATIONS[label]
            with self.subTest(label=label):
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line_no, line = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line_no, label)
                self.assertEqual(declaration_at(texts[label], line_no), decl, line)
                if kind == "decide":
                    self.assertIn("`decide` proved that the proposition", line, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "ContextualityBeyondChshMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
