"""Statement mutations of DiscreteFisher that must fail to compile.

Each mutation changes a definition, a hypothesis or a theorem statement so that a statement
of the module becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. The unmutated source is compiled first as a control: without it a
broken build would reject every mutant. Gated like the other real-Lean mutation tests. The
module imports nothing, so no library build is needed.

Variants that are deliberately absent because the changed statement is still true:
- weakening `amp_step_min_strict` to `<=`: that is `amp_step_min`;
- swapping the two entries in `mid_exact` or `mean_split`: both are symmetric in `a, b`;
- replacing `i + 1 < n` in `energy_bump` by `i + 2 <= n`: the same hypothesis.

Two kinds of evidence. A nonzero return code shows only that the mutant does not compile.
For the mutants in WITNESSES the test also shows that the mutated statement elaborates and
is false: it appends one `example : False` that applies the mutated theorem itself to
concrete integers. The test then requires every error of the mutant to lie before the
appended block. The remaining mutant changes a definition used in longer statements; for it
the evidence is the failed compile only.
"""
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/DiscreteFisher.lean"

MUTATIONS = {
    "M1_second_order_term_halved": [
        "      pair p c + pair c q + e * (2 * (2 * c - p - q)) + 2 * (e * e) := by\n",
        "      pair p c + pair c q + e * (2 * (2 * c - p - q)) + 1 * (e * e) := by\n"
    ],
    "M2_first_order_term_with_the_other_sign": [
        "      pair p c + pair c q + e * (2 * (2 * c - p - q)) + 2 * (e * e) := by\n",
        "      pair p c + pair c q + e * (2 * (p + q - 2 * c)) + 2 * (e * e) := by\n"
    ],
    "M3_flat_means_sum_equals_middle": [
        "theorem first_order_zero_iff (p c q : Int) : 2 * (2 * c - p - q) = 0 ↔ p + q = 2 * c := by\n",
        "theorem first_order_zero_iff (p c q : Int) : 2 * (2 * c - p - q) = 0 ↔ p + q = c := by\n"
    ],
    "M4_least_value_without_the_flat_condition": [
        "theorem amp_step_min (p c q e : Int) (h : p + q = 2 * c) :\n",
        "theorem amp_step_min (p c q e : Int) :\n"
    ],
    "M5_mid_form_with_the_difference_of_roots": [
        "    (b * b - a * a) * (b * b - a * a) = pair a b * ((a + b) * (a + b)) := by\n",
        "    (b * b - a * a) * (b * b - a * a) = pair a b * ((a - b) * (a - b)) := by\n"
    ],
    "M6_forward_remainder_with_two_a": [
        "      4 * (pair a b * (a * a)) + (b - a) * (b - a) * (b - a) * (b + 3 * a) := by\n",
        "      4 * (pair a b * (a * a)) + (b - a) * (b - a) * (b - a) * (b + 2 * a) := by\n"
    ],
    "M7_mean_form_at_least_four_pair": [
        "    2 * ((b * b - a * a) * (b * b - a * a)) ≤ 4 * (pair a b * (a * a + b * b)) := by\n",
        "    2 * ((b * b - a * a) * (b * b - a * a)) ≥ 4 * (pair a b * (a * a + b * b)) := by\n"
    ],
    "M8_chain_step_at_an_end_entry": [
        "theorem energy_bump (a : Nat → Int) (i n : Nat) (e : Int) (h : i + 1 < n) :\n",
        "theorem energy_bump (a : Nat → Int) (i n : Nat) (e : Int) (h : i < n) :\n"
    ],
    "M9_energy_pairs_an_entry_with_itself": [
        "  | n + 1 => energy a n + pair (a n) (a (n + 1))\n",
        "  | n + 1 => energy a n + pair (a n) (a n)\n"
    ],
}

WITNESS_HEADER = """
-- witness block
namespace WitnessedDifference.DiscreteFisher
"""

# Counterexamples, checked in the mutant file against the mutated theorem itself.
WITNESSES = {
    # 0, 0, 0 with the middle moved by 1: the two terms go from 0 to 2, not to 1.
    "M1_second_order_term_halved":
        "absurd (amp_step 0 0 0 1) (by decide)",
    # 0, 1, 0 with the middle moved by 1: the two terms go from 2 to 8, not to 0.
    "M2_first_order_term_with_the_other_sign":
        "absurd (amp_step 0 1 0 1) (by decide)",
    # 1, 1, 1 is flat and 1 + 1 is not 1.
    "M3_flat_means_sum_equals_middle":
        "absurd ((first_order_zero_iff 1 1 1).1 (by decide)) (by decide)",
    # 0, 0, 2 with the middle moved by 1: the two terms go down from 4 to 2.
    "M4_least_value_without_the_flat_condition":
        "absurd (amp_step_min 0 0 2 1) (by decide)",
    # a = 1, b = 2: 9 on the left, 1 on the right.
    "M5_mid_form_with_the_difference_of_roots":
        "absurd (mid_exact 1 2) (by decide)",
    # a = 1, b = 2: 9 on the left, 8 on the right.
    "M6_forward_remainder_with_two_a":
        "absurd (forward_split 1 2) (by decide)",
    # a = 1, b = 2: 18 is not at least 20.
    "M7_mean_form_at_least_four_pair":
        "absurd (mean_le 1 2) (by decide)",
    # The zero table on two entries, the last one moved by 1: the sum goes from 0 to 1, not 2.
    "M8_chain_step_at_an_end_entry":
        "absurd (energy_bump (fun _ => 0) 0 1 1 (by decide)) (by decide)",
}

ERROR_LINE = re.compile(r"DiscreteFisherMutant\.lean:(\d+):\d+: error")


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class DiscreteFisherMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_witness_block_compiles_on_the_original(self):
        """The witness header is well formed; only the witness terms may fail."""
        result = self._compile(self.original + WITNESS_HEADER +
                               "end WitnessedDifference.DiscreteFisher\n")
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
                        "\nend WitnessedDifference.DiscreteFisher\n")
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
            path = tmp / "DiscreteFisherMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
