"""Statement mutations of StabilizerCodeDecoding that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture table so that the
statement becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. Gated like the other real-Lean mutation tests. The module imports
PauliStrings, WdpBatch6 and ToricSyndromeCorrespondence; each copy is compiled with
`lake env lean`, so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample from a fixture; all refutations are appended to the unmutated
  module and must compile with no `sorry`. This shows the mutated statement is false,
  independently of why the mutated proof script stops.

Speed: a mutant is compiled on a copy of the module cut after the section that holds the
mutated declaration, so the census over the 1024 strings of section 7 (and, for every
mutant outside section 6, the Choi enumerations) is not recompiled. The refutations need
only sections 1 to 5. The unmutated module is compiled once in full.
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
SOURCE = ROOT / "lean4/WitnessedDifference/StabilizerCodeDecoding.lean"
END = "end WitnessedDifference.StabilizerCodeDecoding"
SECTIONS = ["/-! ## %d." % k for k in range(1, 8)]
REFUTATION_SECTION = 5

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_necessity_drops_closure": (
        "    (hB : ∀ a b, B a → B b → B (X.add a b)) (E : List V) (D : S → V)\n",
        "    (E : List V) (D : S → V)\n",
        "decoder_forces_pairs", "refute"),
    "M2_criterion_drops_closure": (
        "    (hB : ∀ a b, B a → B b → B (X.add a b)) (E : List V) :\n    (∃ D",
        "    (E : List V) :\n    (∃ D",
        "syndrome_recovery_iff", "refute"),
    "M3_capacity_drops_factor_two": (
        "(hd : ∀ c, Q c = Y.zero → wt c < d → B c) (ht : 2 * t < d) (e e' : V)",
        "(hd : ∀ c, Q c = Y.zero → wt c < d → B c) (ht : t < d) (e e' : V)",
        "unique_class_within_capacity", "refute"),
    "M4_radius_off_by_one": (
        "theorem capacity_radius (d : Nat) (hd : 1 ≤ d) : 2 * ((d - 1) / 2) < d := by",
        "theorem capacity_radius (d : Nat) (hd : 1 ≤ d) : 2 * ((d - 1) / 2) + 1 < d := by",
        "capacity_radius", "refute"),
    "M5_decoder_drops_syndrome_match": (
        "wt (D (Q e)) ≤ t ∧ Q (D (Q e)) = Q e)",
        "wt (D (Q e)) ≤ t)",
        "bounded_decoder_recovers", "refute"),
    "M6_kernel_form_drops_additivity": (
        "    (hQ : ∀ a b, Q (X.add a b) = Y.add (Q a) (Q b)) (E : List V) :\n    PairCondition",
        "    (E : List V) :\n    PairCondition",
        "pairs_iff_kernel", "refute"),
    "M7_syndrome_additivity_drops_length": (
        "theorem syn_xorL (M : List (List Bool)) (u v : List Bool) (h : u.length = v.length) :",
        "theorem syn_xorL (M : List (List Bool)) (u v : List Bool) :",
        "syn_xorL", "refute"),
    "M8_weight_strict_triangle": (
        "theorem wtL_xorL_le : ∀ u v : List Bool, wtL (xorL u v) ≤ wtL u + wtL v",
        "theorem wtL_xorL_le : ∀ u v : List Bool, wtL (xorL u v) + 1 ≤ wtL u + wtL v",
        "wtL_xorL_le", "refute"),
    "M9_meron_weight_one_unrecoverable": (
        "∀ e, e ∈ bondsUpTo 2 →",
        "∀ e, e ∈ bondsUpTo 1 →",
        "meron_weight_two_unrecoverable", "decide"),
    "M10_meron_wrong_gauge": (
        "(fun b => b = (false, false, false) ∨ b = (true, true, true)) D e",
        "(fun b => b = (false, false, false) ∨ b = (true, true, false)) D e",
        "meron_gauge_all_recoverable", "decide"),
    "M11_cylinder_logical_weight_two": (
        "wtL (xorL (xorL (unit10 1) (unit10 3)) (unit10 5)) = 3 ∧",
        "wtL (xorL (xorL (unit10 1) (unit10 3)) (unit10 5)) = 2 ∧",
        "cylinder_distance_three", "decide"),
    "M12_cylinder_vectors_equal": (
        "unit10 6 ≠ unit10 7 ∧",
        "unit10 6 = unit10 7 ∧",
        "cylinder_class_not_vector", "decide"),
    "M13_cylinder_face_table_entry": (
        "[[true, false, true, false, false, false, true, true, false, false],",
        "[[true, false, true, false, false, false, true, true, false, true],",
        "cylinder_distance_three", "decide"),
    "M14_five_qubit_distance_four": (
        "pwt p ≤ 2 → isLogical p = false) ∧",
        "pwt p ≤ 3 → isLogical p = false) ∧",
        "five_qubit_distance_three", "refute"),
    "M15_erasure_count": (
        "fun w => pwt (word w) != 0).length = 105 ∧",
        "fun w => pwt (word w) != 0).length = 106 ∧",
        "two_qubit_erasure_detectable", "decide"),
    "M16_pairs_reconstruct": (
        "(choose 3 (List.range 5)).all fun A =>",
        "(choose 2 (List.range 5)).all fun A =>",
        "every_triple_reconstructs", "decide"),
    "M17_stabilizer_weight_count": (
        "(stab5.filter fun s => pwt s == 4).length = 15 ∧",
        "(stab5.filter fun s => pwt s == 4).length = 16 ∧",
        "five_qubit_stabilizer", "decide"),
    "M18_choi_bound_drops_lengths": (
        "    (L : Pauli) (hL : L.x.length = L.z.length) (a b : Bool) (hab : (a || b) = true)",
        "    (L : Pauli) (a b : Bool) (hab : (a || b) = true)",
        "logical_weight_from_choi", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_necessity_drops_closure": """
example (H : ∀ {V S : Type} (X : XorSpace V) (Q : V → S) (B : V → Prop) (E : List V)
    (D : S → V), (∀ e, e ∈ E → Recovers X Q B D e) → PairCondition X Q B E) : False := by
  have h := H bondSpace meronPlaquetteSyndrome (fun b => b = (true, true, true))
    [(false, false, false)] (fun _ => (true, true, true)) (by unfold Recovers; decide)
  exact absurd (h _ (List.mem_singleton.2 rfl) _ (List.mem_singleton.2 rfl) rfl) (by decide)
""",
    "M2_criterion_drops_closure": """
example (H : ∀ {V S : Type} [DecidableEq S] (X : XorSpace V) (Q : V → S) (B : V → Prop)
    (E : List V), (∃ D : S → V, ∀ e, e ∈ E → Recovers X Q B D e) ↔ PairCondition X Q B E) :
    False := by
  have h := (H bondSpace meronPlaquetteSyndrome (fun b => b = (true, true, true))
    [(false, false, false)]).1 ⟨fun _ => (true, true, true), by unfold Recovers; decide⟩
  exact absurd (h _ (List.mem_singleton.2 rfl) _ (List.mem_singleton.2 rfl) rfl) (by decide)
""",
    "M3_capacity_drops_factor_two": """
example (H : ∀ {V S : Type} (X : XorSpace V) (Y : XorSpace S) (Q : V → S)
    (hQ : ∀ a b, Q (X.add a b) = Y.add (Q a) (Q b)) (wt : V → Nat)
    (hwt : ∀ a b, wt (X.add a b) ≤ wt a + wt b) (B : V → Prop) (d t : Nat)
    (hd : ∀ c, Q c = Y.zero → wt c < d → B c) (ht : t < d) (e e' : V)
    (he : wt e ≤ t) (he' : wt e' ≤ t) (hs : Q e = Q e'), B (X.add e e')) : False := by
  have := H bondSpace plaqSpace meronPlaquetteSyndrome meron_syndrome_additive bondWeight
    bondWeight_add_le bondZero 3 2 meron_closed_light_is_zero (by decide)
    (true, false, false) (false, true, true) (by decide) (by decide) rfl
  exact absurd this (by unfold bondZero; decide)
""",
    "M4_radius_off_by_one": """
example (H : ∀ d : Nat, 1 ≤ d → 2 * ((d - 1) / 2) + 1 < d) : False :=
  absurd (H 1 (Nat.le_refl 1)) (by decide)
""",
    "M5_decoder_drops_syndrome_match": """
example (H : ∀ {V S : Type} (X : XorSpace V) (Y : XorSpace S) (Q : V → S)
    (hQ : ∀ a b, Q (X.add a b) = Y.add (Q a) (Q b)) (wt : V → Nat)
    (hwt : ∀ a b, wt (X.add a b) ≤ wt a + wt b) (B : V → Prop) (d t : Nat)
    (hd : ∀ c, Q c = Y.zero → wt c < d → B c) (ht : 2 * t < d) (D : S → V)
    (hD : ∀ e, wt e ≤ t → wt (D (Q e)) ≤ t) (e : V) (he : wt e ≤ t),
    Recovers X Q B D e) : False := by
  have := H bondSpace plaqSpace meronPlaquetteSyndrome meron_syndrome_additive bondWeight
    bondWeight_add_le bondZero 3 1 meron_closed_light_is_zero (by decide)
    (fun _ => (false, false, false)) (fun _ _ => by decide) (true, false, false) (by decide)
  exact absurd this (by unfold Recovers bondZero; decide)
""",
    "M6_kernel_form_drops_additivity": """
example (H : ∀ {V S : Type} (X : XorSpace V) (Y : XorSpace S) (Q : V → S) (B : V → Prop)
    (E : List V), PairCondition X Q B E ↔
      ∀ e, e ∈ E → ∀ f, f ∈ E → Q (X.add e f) = Y.zero → B (X.add e f)) : False := by
  have h := (H bondSpace plaqSpace (fun _ => (true, true)) bondZero
    [(false, false, false), (true, false, false)]).2
    (fun _ _ _ _ hk => absurd hk (by decide))
  have := h (false, false, false) (by decide) (true, false, false) (by decide) rfl
  exact absurd this (by unfold bondZero; decide)
""",
    "M7_syndrome_additivity_drops_length": """
example (H : ∀ (M : List (List Bool)) (u v : List Bool),
    syn M (xorL u v) = xorL (syn M u) (syn M v)) : False :=
  absurd (H [[true, true]] [true] [true, true]) (by decide)
""",
    "M8_weight_strict_triangle": """
example (H : ∀ u v : List Bool, wtL (xorL u v) + 1 ≤ wtL u + wtL v) : False :=
  absurd (H [] []) (by decide)
""",
    "M14_five_qubit_distance_four": """
example (H : ∀ p : Pauli, p.x.length = 5 → p.z.length = 5 → pwt p ≤ 3 →
    isLogical p = false) : False :=
  absurd (H (word [.I, .Z, .Z, .I, .Y]) (by decide) (by decide) (by decide)) (by decide)
""",
    "M18_choi_bound_drops_lengths": """
example (H : ∀ (G : List Pauli), (∀ g, g ∈ G → pwt g = 0 ∨ 4 ≤ pwt g) → ∀ (L : Pauli)
    (a b : Bool), (a || b) = true → memXZ G ⟨0, L.x ++ [a], L.z ++ [b]⟩ = true →
    3 ≤ pwt L) : False :=
  absurd (H [⟨0, [false], [false, true]⟩] (by decide) ⟨0, [], [false]⟩ false true rfl
    (by decide)) (by decide)
""",
}

DECL_START = re.compile(
    r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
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


def section_of(text, position):
    """1-based index of the section containing character offset `position`."""
    starts = [text.index(marker) for marker in SECTIONS]
    return max([k + 1 for k, s in enumerate(starts) if s <= position] or [0])


def cut_after(text, section):
    """The module truncated after section `section`, closed with the namespace end."""
    if section >= len(SECTIONS):
        return text
    return text[:text.index(SECTIONS[section])] + END + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class StabilizerCodeDecodingMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_sections_are_in_order(self):
        starts = [self.original.index(marker) for marker in SECTIONS]
        self.assertEqual(starts, sorted(starts))
        self.assertEqual(self.original.count(END), 1)

    def test_refutations_compile(self):
        block = "\n".join(REFUTATIONS.values())
        text = cut_after(self.original, REFUTATION_SECTION)
        result = self._compile(text.replace(END, block + "\n" + END, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {}
        for label, (old, new, _decl, _kind) in MUTATIONS.items():
            section = section_of(self.original, self.original.index(old))
            self.assertLess(section, len(SECTIONS), label + " mutates the census section")
            texts[label] = cut_after(self.original.replace(old, new, 1), section)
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
            path = tmp / "StabilizerCodeDecodingMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
