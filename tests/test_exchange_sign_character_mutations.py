"""Statement mutations of ExchangeSignCharacter that must fail to compile.

Each mutation changes a definition or a theorem statement so that a statement of the module
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. The unmutated source is compiled first as a control: without it a broken build would
reject every mutant. Gated like the other real-Lean mutation tests. The module imports
TorsorAndOperations and FiniteToContinuum.FiniteCyclicDuality, so the library build must
exist under .lake/build/lib/lean.

Two kinds of evidence. A nonzero return code shows only that the mutant does not compile,
not why: a mutant that drops a hypothesis also breaks the proof that uses it. So every
mutant also has a WITNESSES entry. The test appends to the mutant one `example : False`
that applies the mutated theorem itself to a concrete counterexample (the trivial
character, the sign character, a constant label, the label falseNegative). The mutated
theorem enters the environment even though its proof fails, so the example type-checks
only if the mutated statement elaborates as written and the named instance refutes it. The
test then requires every error of the mutant to lie before the appended block, and rejects
a witness that is or uses a placeholder (no `sorry` warning at or after the block).

Variants that are deliberately absent because the changed statement is still true:
- exchanging the two disjuncts of character_classification or of
  relative_label_classification (a disjunction is symmetric);
- choosing the other basepoint in sign_relative_is_label (both basepoints give a label).
"""
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/ExchangeSignCharacter.lean"

MUTATIONS = {
    "M1_negative_squares_to_negative": [
        "  | .negative, .negative => .positive\n",
        "  | .negative, .negative => .negative\n",
    ],
    "M2_only_the_sign_character": [
        "    (∀ g, c.map g = trivialCharacter.map g) ∨\n"
        "      (∀ g, c.map g = signCharacter.map g) := by\n",
        "    (∀ g, c.map g = signCharacter.map g) := by\n",
    ],
    "M3_laws_force_nontrivial": [
        "    ¬ OperationalNontrivial trivialCharacter := fun h => h rfl\n",
        "    OperationalNontrivial trivialCharacter := fun h => h rfl\n",
    ],
    "M4_negative_without_nontriviality": [
        "    (h : OperationalNontrivial c) : c.map .r = .negative := by\n",
        "    : c.map .r = .negative := by\n",
    ],
    "M5_sign_unique_without_nontriviality": [
        "    (h : OperationalNontrivial c) : ∀ g, c.map g = signCharacter.map g := by\n",
        "    : ∀ g, c.map g = signCharacter.map g := by\n",
    ],
    "M6_sign_toInt_plus_one": [
        "    (h : OperationalNontrivial c) : Polarity.toInt (c.map .r) = -1 := by\n",
        "    (h : OperationalNontrivial c) : Polarity.toInt (c.map .r) = 1 := by\n",
    ],
    "M7_nontrivial_iff_not_faithful": [
        "    OperationalNontrivial c ↔ ∀ a b, c.map a = c.map b → a = b := by\n",
        "    OperationalNontrivial c ↔ ¬ ∀ a b, c.map a = c.map b → a = b := by\n",
    ],
    "M8_nontrivial_iff_labels_agree": [
        "      relativeValue c base (counterpart base) ≠ relativeValue c base base := by\n",
        "      relativeValue c base (counterpart base) = relativeValue c base base := by\n",
    ],
    "M9_sign_relative_preserved_by_counterpart": [
        "    relativeValue signCharacter base (counterpart x) =\n"
        "      Polarity.neg (relativeValue signCharacter base x) := by\n",
        "    relativeValue signCharacter base (counterpart x) =\n"
        "      relativeValue signCharacter base x := by\n",
    ],
    "M10_basepoint_flip_without_negation": [
        "    relativeValue signCharacter false x =\n"
        "      Polarity.neg (relativeValue signCharacter true x) := by\n",
        "    relativeValue signCharacter false x =\n"
        "      relativeValue signCharacter true x := by\n",
    ],
    "M11_relative_label_without_negation": [
        "  ∀ x, label (counterpart x) = Polarity.neg (label x)\n",
        "  ∀ x, label (counterpart x) = label x\n",
    ],
    "M12_label_unique_without_basepoint": [
        "    (hrel : IsRelativeLabel label) (hbase : label false = .positive) :\n",
        "    (hrel : IsRelativeLabel label) :\n",
    ],
    "M13_global_neg_without_relative_hypothesis": [
        "theorem global_neg_preserves_relative (label : Bool → Polarity)\n"
        "    (hrel : IsRelativeLabel label) :\n",
        "theorem global_neg_preserves_relative (label : Bool → Polarity)\n"
        "    :\n",
    ],
    "M14_sign_character_positive_on_exchange": [
        "      signCharacter.map .e = .positive ∧ signCharacter.map .r = .negative :=\n",
        "      signCharacter.map .e = .positive ∧ signCharacter.map .r = .positive :=\n",
    ],
    "M15_toInt_additive": [
        "theorem toInt_mul (a b : Polarity) : toInt (mul a b) = toInt a * toInt b := by\n",
        "theorem toInt_mul (a b : Polarity) : toInt (mul a b) = toInt a + toInt b := by\n",
    ],
    "M16_the_two_labels_equal": [
        "theorem falsePositive_ne_falseNegative : falsePositive ≠ falseNegative := fun h => by\n",
        "theorem falsePositive_ne_falseNegative : falsePositive = falseNegative := fun h => by\n",
    ],
    "M17_constant_label_is_relative": [
        "theorem falsePositive_isRelativeLabel : IsRelativeLabel falsePositive := by\n",
        "theorem falsePositive_isRelativeLabel : IsRelativeLabel (fun _ => Polarity.positive) := by\n",
    ],
    "M18_fixed_point_without_involution": [
        "    (hinv : ∀ h, f (f h) = h) : ∃ h, f h = h := by\n",
        "    : ∃ h, f h = h := by\n",
    ],
    "M19_three_cycle_of_order_three_not_identity": [
        "    ∃ h : ThreeHistory, rotateThree (rotateThree h) ≠ h :=\n",
        "    ∃ h : ThreeHistory, rotateThree (rotateThree (rotateThree h)) ≠ h :=\n",
    ],
    "M20_no_involution_of_three_points": [
        "    ¬ ∃ f : ThreeHistory → ThreeHistory, (∀ h, f (f h) = h) ∧ (∀ h, f h ≠ h) :=\n",
        "    ¬ ∃ f : ThreeHistory → ThreeHistory, (∀ h, f (f h) = h) :=\n",
    ],
    "M21_trivial_equals_sign": [
        "theorem trivial_ne_sign : trivialCharacter ≠ signCharacter := fun h => by\n",
        "theorem trivial_ne_sign : trivialCharacter = signCharacter := fun h => by\n",
    ],
    "M22_every_character_is_the_sign": [
        "    c = trivialCharacter ∨ c = signCharacter :=\n",
        "    c = signCharacter :=\n",
    ],
    "M23_index_zero_iff_nontrivial": [
        "    characterIndex c = 1 ↔ OperationalNontrivial c := by\n",
        "    characterIndex c = 0 ↔ OperationalNontrivial c := by\n",
    ],
    "M24_index_round_trip_without_bound": [
        "theorem characterIndex_indexCharacter (k : Nat) (hk : k < 2) :\n",
        "theorem characterIndex_indexCharacter (k : Nat) :\n",
    ],
    "M25_der174_characters_all_index_zero": [
        "        (FiniteToContinuum.FiniteCyclicDuality.ofIndex 2 (characterIndex c) (by decide)).toFun x :=\n",
        "        (FiniteToContinuum.FiniteCyclicDuality.ofIndex 2 0 (by decide)).toFun x :=\n",
    ],
    "M26_relative_value_ignores_displacement": [
        "  c.map (c2Displacement base x)\n",
        "  c.map .e\n",
    ],
}

# Counterexamples, checked inside the mutant against the mutated theorem itself.
WITNESSES = {
    "M1_negative_squares_to_negative":
        "absurd (Polarity.toInt_mul .negative .negative) (by decide)",
    "M2_only_the_sign_character":
        "absurd (character_classification trivialCharacter .r) (by decide)",
    "M3_laws_force_nontrivial": "character_laws_do_not_force_nontrivial rfl",
    "M4_negative_without_nontriviality":
        "absurd (nontrivial_exchange_is_negative trivialCharacter) (by decide)",
    "M5_sign_unique_without_nontriviality":
        "absurd (nontrivial_character_unique trivialCharacter .r) (by decide)",
    "M6_sign_toInt_plus_one":
        "absurd (nontrivial_exchange_toInt signCharacter (by intro h; cases h)) (by decide)",
    "M7_nontrivial_iff_not_faithful":
        "(operational_nontrivial_iff_faithful signCharacter).1 (by intro h; cases h) "
        "(fun a b h => by cases a <;> cases b <;> first | rfl | cases h)",
    "M8_nontrivial_iff_labels_agree":
        "absurd ((operational_nontrivial_iff_labels_separate signCharacter false).1 "
        "(by intro h; cases h)) (by decide)",
    "M9_sign_relative_preserved_by_counterpart":
        "absurd (sign_exchange_relative false false) (by decide)",
    "M10_basepoint_flip_without_negation":
        "absurd (sign_global_basepoint_flip false) (by decide)",
    "M11_relative_label_without_negation":
        "(relative_label_classification (fun _ => .positive) (fun _ => rfl)).elim "
        "(fun h => absurd (h true) (by decide)) (fun h => absurd (h false) (by decide))",
    "M12_label_unique_without_basepoint":
        "absurd (relative_label_unique_after_basepoint falseNegative "
        "(by intro x; cases x <;> rfl) false) (by decide)",
    "M13_global_neg_without_relative_hypothesis":
        "absurd (global_neg_preserves_relative (fun _ => .positive) false) (by decide)",
    "M14_sign_character_positive_on_exchange":
        "absurd trivial_and_sign_are_characters.2.2.2 (by decide)",
    "M15_toInt_additive": "absurd (Polarity.toInt_mul .positive .positive) (by decide)",
    "M16_the_two_labels_equal":
        "absurd (congrFun falsePositive_ne_falseNegative false) (by decide)",
    "M17_constant_label_is_relative":
        "absurd (falsePositive_isRelativeLabel false) (by decide)",
    "M18_fixed_point_without_involution":
        "match three_involution_has_fixed_point rotateThree with "
        "| ⟨h, hh⟩ => by cases h <;> cases hh",
    "M19_three_cycle_of_order_three_not_identity":
        "match three_cycle_is_not_involution with | ⟨h, hh⟩ => hh (by cases h <;> rfl)",
    "M20_no_involution_of_three_points": "no_free_three_involution ⟨id, fun _ => rfl⟩",
    "M21_trivial_equals_sign":
        "absurd (congrArg (fun c => ExchangeCharacter.map c .r) trivial_ne_sign) (by decide)",
    "M22_every_character_is_the_sign":
        "absurd (congrArg (fun c => ExchangeCharacter.map c .r) "
        "(character_eq_trivial_or_sign trivialCharacter)) (by decide)",
    "M23_index_zero_iff_nontrivial":
        "absurd ((characterIndex_eq_one_iff_nontrivial signCharacter).2 "
        "(by intro h; cases h)) (by decide)",
    "M24_index_round_trip_without_bound":
        "absurd (characterIndex_indexCharacter 2) (by decide)",
    "M25_der174_characters_all_index_zero":
        "match der174_character_has_exchange_character "
        "(FiniteToContinuum.FiniteCyclicDuality.ofIndex 2 1 (by decide)) with "
        "| ⟨_, h⟩ => absurd (h 1) (by decide)",
    "M26_relative_value_ignores_displacement":
        "absurd ((operational_nontrivial_iff_labels_separate signCharacter false).1 "
        "(by intro h; cases h)) (by decide)",
}

WITNESS_HEADER = (
    "\n-- witness block\n"
    "namespace WitnessedDifference.ExchangeSignCharacter\n"
    "open OmegaCodex.PrimitiveDifference\n"
    "open OmegaCodex.TorsorAndOperations\n"
)
ERROR_LINE = re.compile(r"ExchangeSignCharacterMutant\.lean:(\d+):\d+: error")
PLACEHOLDER_LINE = re.compile(
    r"ExchangeSignCharacterMutant\.lean:(\d+):\d+: warning: declaration uses [`']sorry[`']")



@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ExchangeSignCharacterMutationTests(unittest.TestCase):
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

    def test_every_mutant_has_a_witness(self):
        self.assertEqual(set(WITNESSES), set(MUTATIONS))

    def test_witnessed_mutants_are_false_statements(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                old, new = MUTATIONS[label]
                mutant = self.original.replace(old, new, 1)
                block_start = mutant.count("\n") + 2
                text = (mutant + WITNESS_HEADER + "example : False :=\n  " + term +
                        "\nend WitnessedDifference.ExchangeSignCharacter\n")
                result = self._compile(text)
                out = result.stdout + result.stderr
                lines = [int(n) for n in ERROR_LINE.findall(out)]
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                self.assertTrue(lines, label + ": no located error\n" + out)
                self.assertLess(max(lines), block_start,
                                label + ": the witness does not refute the mutated "
                                "statement (inconclusive)\n" + out)
                late = [int(n) for n in PLACEHOLDER_LINE.findall(out)
                        if int(n) >= block_start]
                self.assertFalse(late, label + ": the witness uses a placeholder\n" + out)

    def test_witnesses_name_no_placeholder(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                self.assertNotRegex(term, r"\bsorry\b|\badmit\b", label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "ExchangeSignCharacterMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
