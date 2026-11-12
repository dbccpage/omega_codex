"""Statement mutations of LogFormEnclosures that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture so that the statement
becomes false. A mutation that still compiles means the theorem did not carry the content
it claims. Gated like the other real-Lean mutation tests. The module imports
ForwardDifferenceCertificates; each copy is compiled with `lake env lean`, so the module
itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how its
falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False` with an
  explicit counterexample; all refutations are appended to the unmutated module and must
  compile with no `sorry`. This shows the mutated statement is false, independently of why
  the mutated proof script stops.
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
SOURCE = ROOT / "lean4/WitnessedDifference/LogFormEnclosures.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_step_drops_index_hypothesis": (
        "theorem sq_step {i : Nat} (hi : 1 ≤ i) :",
        "theorem sq_step {i : Nat} :",
        "sq_step", "refute"),
    "M2_telescoping_bound_shifted": (
        "∀ k : Nat, tailSum (fun i => recip i * recip i) n k ≤ recip n - recip (n + k)\n",
        "∀ k : Nat, tailSum (fun i => recip i * recip i) n k ≤ recip (n + 1) - recip (n + k + 1)\n",
        "sq_tail_le", "refute"),
    "M3_modulus_k_not_k_plus_one": (
        "theorem l2_cauchy_modulus (k n j : Nat) (hn : k + 1 ≤ n) :",
        "theorem l2_cauchy_modulus (k n j : Nat) (hn : k ≤ n) :",
        "l2_cauchy_modulus", "refute"),
    "M4_norm_bound_one": (
        "theorem l2_norm_le_two (N : Nat) : sqDist (harm N) (harm 0) N ≤ 2 := by",
        "theorem l2_norm_le_two (N : Nat) : sqDist (harm N) (harm 0) N ≤ 1 := by",
        "l2_norm_le_two", "refute"),
    "M5_l1_gap_three_quarters": (
        "recip 2 ≤ linDist (harm (n + n)) (harm n) (n + n) := by",
        "recip 2 + recip 4 ≤ linDist (harm (n + n)) (harm n) (n + n) := by",
        "l1_gap", "refute"),
    "M6_l1_gap_drops_positivity": (
        "theorem l1_gap {n : Nat} (hn : 1 ≤ n) :",
        "theorem l1_gap {n : Nat} :",
        "l1_gap", "refute"),
    "M7_unbounded_slope_one": (
        "∀ k : Nat, natQ k * recip 2 + 1 ≤ linDist (harm (2 ^ k)) (harm 0) (2 ^ k)",
        "∀ k : Nat, natQ k + 1 ≤ linDist (harm (2 ^ k)) (harm 0) (2 ^ k)",
        "coordinate_sum_unbounded", "refute"),
    "M8_no_limit_unsquared": (
        "    recip (M + 1) * recip (M + 1) ≤ sqDist (harm N) f B := by",
        "    recip (M + 1) ≤ sqDist (harm N) f B := by",
        "no_finite_support_limit", "refute"),
    "M9_no_limit_drops_length": (
        "    (N B : Nat) (hN : M < N) (hB : M < B) :",
        "    (N B : Nat) (hB : M < B) :",
        "no_finite_support_limit", "refute"),
    "M10_bridge_off_by_one": (
        "sqDist (harm (n + j)) (harm n) (n + j) = tailSum (fun i => recip i * recip i) n j := by",
        "sqDist (harm (n + j)) (harm n) (n + j) = tailSum (fun i => recip i * recip i) n (j + 1) := by",
        "harm_sqDist", "refute"),
    "M11_modulus_precision_tightened": (
        "    sqDist (harm (n + j)) (harm n) (n + j) < recip (k + 1) := by",
        "    sqDist (harm (n + j)) (harm n) (n + j) < recip (k + 2) := by",
        "l2_cauchy_modulus", "refute"),
    "M13_sumMap_bridge_drops_diagonal": (
        "theorem harm_sumMap (φ : Q → Q → Q) (hφ : ∀ a, φ a a = 0) (n : Nat) :",
        "theorem harm_sumMap (φ : Q → Q → Q) (n : Nat) :",
        "harm_sumMap", "refute"),
    "M14_l1_bridge_off_by_one": (
        "    linDist (harm (n + j)) (harm n) (n + j) = tailSum recip n j := by",
        "    linDist (harm (n + j)) (harm n) (n + j) = tailSum recip n (j + 1) := by",
        "harm_linDist", "refute"),
    "M15_difference_sign_swapped": (
        "theorem harm_diff_nonneg (n j i : Nat) : 0 ≤ harm (n + j) i - harm n i := by",
        "theorem harm_diff_nonneg (n j i : Nat) : 0 ≤ harm n i - harm (n + j) i := by",
        "harm_diff_nonneg", "refute"),
    "M16_coordinate_sum_off_by_one": (
        "theorem coordinate_sum_harm (N : Nat) : linDist (harm N) (harm 0) N = tailSum recip 0 N := by",
        "theorem coordinate_sum_harm (N : Nat) : linDist (harm N) (harm 0) N = tailSum recip 0 (N + 1) := by",
        "coordinate_sum_harm", "refute"),
    "M17_legacy_control_holds": (
        "theorem modulus_k_fails : ¬ sqDist (harm (0 + 1)) (harm 0) (0 + 1) < recip (0 + 1) := by decide",
        "theorem modulus_k_fails : sqDist (harm (0 + 1)) (harm 0) (0 + 1) < recip (0 + 1) := by decide",
        "modulus_k_fails", "decide"),
    "M12_no_limit_drops_support": (
        "theorem no_finite_support_limit (f : Nat → Q) (M : Nat) (hf : ∀ i, M ≤ i → f i = 0)\n",
        "theorem no_finite_support_limit (f : Nat → Q) (M : Nat)\n",
        "no_finite_support_limit", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_step_drops_index_hypothesis": """
example (H : ∀ {i : Nat}, recip (i + 1) * recip (i + 1) ≤ recip i - recip (i + 1)) : False :=
  absurd (@H 0) (by decide)
""",
    "M2_telescoping_bound_shifted": """
example (H : ∀ {n : Nat}, 1 ≤ n → ∀ k : Nat,
    tailSum (fun i => recip i * recip i) n k ≤ recip (n + 1) - recip (n + k + 1)) : False :=
  absurd (H (n := 1) (Nat.le_refl 1) 1) (by decide)
""",
    "M3_modulus_k_not_k_plus_one": """
example (H : ∀ (k n j : Nat), k ≤ n →
    sqDist (harm (n + j)) (harm n) (n + j) < recip (k + 1)) : False :=
  absurd (H 0 0 2 (Nat.le_refl 0)) (by decide)
""",
    "M4_norm_bound_one": """
example (H : ∀ N : Nat, sqDist (harm N) (harm 0) N ≤ 1) : False :=
  absurd (H 2) (by decide)
""",
    "M5_l1_gap_three_quarters": """
example (H : ∀ {n : Nat}, 1 ≤ n →
    recip 2 + recip 4 ≤ linDist (harm (n + n)) (harm n) (n + n)) : False :=
  absurd (H (n := 1) (Nat.le_refl 1)) (by decide)
""",
    "M6_l1_gap_drops_positivity": """
example (H : ∀ {n : Nat}, recip 2 ≤ linDist (harm (n + n)) (harm n) (n + n)) : False :=
  absurd (@H 0) (by decide)
""",
    "M7_unbounded_slope_one": """
example (H : ∀ k : Nat, natQ k + 1 ≤ linDist (harm (2 ^ k)) (harm 0) (2 ^ k)) : False :=
  absurd (H 1) (by decide)
""",
    "M8_no_limit_unsquared": """
example (H : ∀ (f : Nat → Q) (M : Nat), (∀ i, M ≤ i → f i = 0) → ∀ (N B : Nat), M < N → M < B →
    recip (M + 1) ≤ sqDist (harm N) f B) : False := by
  have hf : ∀ i, 1 ≤ i → (fun i => if i < 1 then (1 : Q) else 0) i = 0 := by
    intro i hi
    show (if i < 1 then (1 : Q) else 0) = 0
    rw [if_neg (Nat.not_lt.mpr hi)]
  exact absurd (H _ 1 hf 2 2 (by decide) (by decide)) (by decide)
""",
    "M9_no_limit_drops_length": """
example (H : ∀ (f : Nat → Q) (M : Nat), (∀ i, M ≤ i → f i = 0) → ∀ (N B : Nat), M < B →
    recip (M + 1) * recip (M + 1) ≤ sqDist (harm N) f B) : False :=
  absurd (H (fun _ => 0) 0 (fun _ _ => rfl) 0 1 (by decide)) (by decide)
""",
    "M10_bridge_off_by_one": """
example (H : ∀ (n j : Nat),
    sqDist (harm (n + j)) (harm n) (n + j) = tailSum (fun i => recip i * recip i) n (j + 1)) :
    False :=
  absurd (H 0 0) (by decide)
""",
    "M11_modulus_precision_tightened": """
example (H : ∀ (k n j : Nat), k + 1 ≤ n →
    sqDist (harm (n + j)) (harm n) (n + j) < recip (k + 2)) : False :=
  absurd (H 0 1 6 (Nat.le_refl 1)) (by decide)
""",
    "M13_sumMap_bridge_drops_diagonal": """
example (H : ∀ (φ : Q → Q → Q) (n j : Nat),
    sumMap φ (harm (n + j)) (harm n) (n + j) = tailSum (fun i => φ (recip i) 0) n j) : False :=
  absurd (H (fun _ _ => 1) 1 0) (by decide)
""",
    "M14_l1_bridge_off_by_one": """
example (H : ∀ (n j : Nat), linDist (harm (n + j)) (harm n) (n + j) = tailSum recip n (j + 1)) :
    False :=
  absurd (H 0 0) (by decide)
""",
    "M15_difference_sign_swapped": """
example (H : ∀ (n j i : Nat), 0 ≤ harm n i - harm (n + j) i) : False :=
  absurd (H 0 1 0) (by decide)
""",
    "M16_coordinate_sum_off_by_one": """
example (H : ∀ N : Nat, linDist (harm N) (harm 0) N = tailSum recip 0 (N + 1)) : False :=
  absurd (H 0) (by decide)
""",
    "M12_no_limit_drops_support": """
example (H : ∀ (f : Nat → Q) (M : Nat) (N B : Nat), M < N → M < B →
    recip (M + 1) * recip (M + 1) ≤ sqDist (harm N) f B) : False :=
  absurd (H (harm 1) 0 1 1 (by decide) (by decide)) (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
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


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class LogFormEnclosuresMutationTests(unittest.TestCase):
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

    def test_refutations_compile(self):
        marker = "end WitnessedDifference.LogFormEnclosures"
        self.assertEqual(self.original.count(marker), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(marker, block + "\n" + marker, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {label: self.original.replace(old, new, 1)
                 for label, (old, new, _decl, _kind) in MUTATIONS.items()}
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
            path = tmp / "LogFormEnclosuresMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
