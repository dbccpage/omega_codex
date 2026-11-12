"""Statement mutations of ExactChannelKernel that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture table so that the
statement becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. Gated like the other real-Lean mutation tests. Each copy is
compiled with `lake env lean`, so the module itself need not be a build root (its imports,
ClassicalCorner and ComponentQuantum, are build roots). The module is small, so each
mutant is the whole file.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample from a fixture; all refutations are appended to the unmutated
  module and must compile with no placeholder proof. This shows the mutated statement is false,
  independently of why the mutated proof script stops.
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
SOURCE = ROOT / "lean4/WitnessedDifference/ExactChannelKernel.lean"
OUTER = "WitnessedDifference.ExactChannelKernel"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_negative_pivot_value_wrong": (
        "qf 2 negPivotTable negPivotVec = -3",
        "qf 2 negPivotTable negPivotVec = -2",
        "neg_pivot_witness", "decide"),
    "M2_zero_pivot_witness_sign_lost": (
        "  | 0 => -1 | 1 => 2 | _ => 0",
        "  | 0 => 1 | 1 => 2 | _ => 0",
        "zero_pivot_witness", "decide"),
    "M3_unlifted_vector_already_negative": (
        "if i = 2 then 1 else 0) = 0 ∧",
        "if i = 2 then 1 else 0) = -1 ∧",
        "lifted_prefix_witness", "decide"),
    "M4_trap_witness_on_positive_axis": (
        "      qf 3 trapTable (fun i => if i = 2 then 1 else 0) = -1 ∧",
        "      qf 3 trapTable (fun i => if i = 1 then 1 else 0) = -1 ∧",
        "leading_minor_trap_matrix", "decide"),
    "M5_witness_lemma_drops_negative_value": (
        "    (h : qf n A v < 0) : ¬ ∀ w : Nat → Int, 0 ≤ qf n A w := by",
        "    : ¬ ∀ w : Nat → Int, 0 ≤ qf n A w := by",
        "not_psd_of_witness", "refute"),
    "M6_h_star_h_two": (
        "theorem h_star_h : GM2.mul (GM2.adj hMat) hMat = GM2.scalar 3 := by decide",
        "theorem h_star_h : GM2.mul (GM2.adj hMat) hMat = GM2.scalar 2 := by decide",
        "h_star_h", "decide"),
    "M7_split_coefficient_one_plus_two_i": (
        "GM2.smul ⟨1, 1⟩ hMat)) (GM2.smul ⟨1, 1⟩ hMat))",
        "GM2.smul ⟨1, 2⟩ hMat)) (GM2.smul ⟨1, 2⟩ hMat))",
        "two_unit_split", "decide"),
    "M8_third_drops_nonzero_denominator": (
        "theorem no_rational_third (a b d : Int) (hd : d ≠ 0) : 3 * (a * a + b * b) ≠ d * d := by",
        "theorem no_rational_third (a b d : Int) : 3 * (a * a + b * b) ≠ d * d := by",
        "no_rational_third", "refute"),
    "M9_single_kraus_drops_nonzero_denominator": (
        "theorem no_single_unit_kraus (c : GaussInt) (d : Int) (hd : d ≠ 0) :",
        "theorem no_single_unit_kraus (c : GaussInt) (d : Int) :",
        "no_single_unit_kraus", "refute"),
    "M10_scaled_entry_coefficient_two": (
        "      ⟨3 * (c.re * c.re + c.im * c.im), 0⟩ := by",
        "      ⟨2 * (c.re * c.re + c.im * c.im), 0⟩ := by",
        "scaled_h_entry", "refute"),
    "M11_gram_second_vector_wrong": (
        "(5 * v 0 + 3 * v 3) * (5 * v 0 + 3 * v 3) + (4 * v 2) * (4 * v 2) := by",
        "(5 * v 0 + 3 * v 3) * (5 * v 0 + 3 * v 3) + (3 * v 2) * (3 * v 2) := by",
        "ad_choi_gram", "refute"),
    "M12_damping_kraus_entry_three": (
        "  | 0, 1 => 4\n",
        "  | 0, 1 => 3\n",
        "ad_kraus_complete", "decide"),
    "M13_transpose_choi_psd": (
        "theorem transpose_choi_not_psd : ¬ ∀ w, 0 ≤ qf 4 choiTranspose w :=",
        "theorem transpose_choi_not_psd : ∀ w, 0 ≤ qf 4 choiTranspose w :=",
        "transpose_choi_not_psd", "refute"),
    "M14_sigma_y_witness_real_first_entry": (
        "GM2.hform sigmaY ⟨0, 1⟩ ⟨2, 0⟩ = ⟨-4, 0⟩",
        "GM2.hform sigmaY ⟨1, 0⟩ ⟨2, 0⟩ = ⟨-4, 0⟩",
        "sigma_y_witness", "decide"),
    "M15_ad_choi_trace_out_24": (
        "(2 * i + 1) (2 * j + 1) = if i = j then 25 else 0",
        "(2 * i + 1) (2 * j + 1) = if i = j then 24 else 0",
        "ad_choi_tp", "decide"),
    "M16_vec_index_convention_swapped": (
        "def vec2 (K : Nat → Nat → Int) (a : Nat) : Int := K (a % 2) (a / 2)",
        "def vec2 (K : Nat → Nat → Int) (a : Nat) : Int := K (a / 2) (a % 2)",
        "ad_choi_tp", "decide"),
    "M17_ad_choi_trace_in": (
        "adChoi (2 * i) (2 * j) + adChoi (2 * i + 1) (2 * j + 1)",
        "adChoi i j + adChoi (i + 2) (j + 2)",
        "ad_choi_tp", "decide"),
    "M18_ad_choi_strictly_positive": (
        "theorem ad_choi_psd (v : Nat → Int) : 0 ≤ qf 4 adChoi v := by",
        "theorem ad_choi_psd (v : Nat → Int) : 0 < qf 4 adChoi v := by",
        "ad_choi_psd", "refute"),
    "M19_lifted_vector_unlifted": (
        "  | 0 => 1 | 1 => -1 | 2 => 1 | _ => 0",
        "  | 0 => 0 | 1 => -1 | 2 => 1 | _ => 0",
        "lifted_prefix_witness", "decide"),
    "M20_trap_second_minor_one": (
        "trapTable 0 0 * trapTable 1 1 - trapTable 0 1 * trapTable 1 0 = 0",
        "trapTable 0 0 * trapTable 1 1 - trapTable 0 1 * trapTable 1 0 = 1",
        "leading_minor_trap_matrix", "decide"),
    "M21_h_matrix_not_hermitian": (
        "def hMat : GM2 := ⟨⟨1, 0⟩, ⟨1, 1⟩, ⟨1, -1⟩, ⟨-1, 0⟩⟩",
        "def hMat : GM2 := ⟨⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨-1, 0⟩⟩",
        "h_star_h", "decide"),
    "M22_sigma_y_value_imaginary": (
        "= ⟨-4, 0⟩ ∧ ¬",
        "= ⟨-4, 1⟩ ∧ ¬",
        "sigma_y_witness", "decide"),
    "M23_hermitian_witness_drops_negative_value": (
        "    (h : (GM2.hform A v0 v1).re < 0) : ¬ ∀ w0 w1, 0 ≤ (GM2.hform A w0 w1).re := by",
        "    : ¬ ∀ w0 w1, 0 ≤ (GM2.hform A w0 w1).re := by",
        "not_hermitian_psd_of_witness", "refute"),
    "M24_single_kraus_scalar_three": (
        "≠ GM2.scalar (d * d) := by\n  intro h",
        "≠ GM2.scalar (3 * d * d) := by\n  intro h",
        "no_single_unit_kraus", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M5_witness_lemma_drops_negative_value": """
example (H : ∀ (n : Nat) (A : Nat → Nat → Int) (v : Nat → Int),
    ¬ ∀ w : Nat → Int, 0 ≤ qf n A w) : False :=
  H 0 (fun _ _ => 0) (fun _ => 0) (fun w => by simp [qf, sumN])
""",
    "M8_third_drops_nonzero_denominator": """
example (H : ∀ a b d : Int, 3 * (a * a + b * b) ≠ d * d) : False := H 0 0 0 rfl
""",
    "M9_single_kraus_drops_nonzero_denominator": """
example (H : ∀ (c : GaussInt) (d : Int),
    GM2.mul (GM2.adj (GM2.smul c hMat)) (GM2.smul c hMat) ≠ GM2.scalar (d * d)) : False :=
  H ⟨0, 0⟩ 0 (by decide)
""",
    "M10_scaled_entry_coefficient_two": """
example (H : ∀ c : GaussInt, (GM2.mul (GM2.adj (GM2.smul c hMat)) (GM2.smul c hMat)).a =
    ⟨2 * (c.re * c.re + c.im * c.im), 0⟩) : False :=
  absurd (H ⟨1, 0⟩) (by decide)
""",
    "M11_gram_second_vector_wrong": """
example (H : ∀ v : Nat → Int, qf 4 adChoi v =
    (5 * v 0 + 3 * v 3) * (5 * v 0 + 3 * v 3) + (3 * v 2) * (3 * v 2)) : False :=
  absurd (H (fun i => if i = 2 then 1 else 0)) (by decide)
""",
    "M13_transpose_choi_psd": """
example (H : ∀ w, 0 ≤ qf 4 choiTranspose w) : False := transpose_choi_not_psd H
""",
    "M18_ad_choi_strictly_positive": """
example (H : ∀ v : Nat → Int, 0 < qf 4 adChoi v) : False :=
  absurd (H (fun _ => 0)) (by decide)
""",
    "M23_hermitian_witness_drops_negative_value": """
example (H : ∀ (A : GM2) (v0 v1 : GaussInt), ¬ ∀ w0 w1, 0 ≤ (GM2.hform A w0 w1).re) :
    False :=
  H (GM2.scalar 1) ⟨0, 0⟩ ⟨0, 0⟩ (fun w0 w1 => by
    cases w0 with
    | mk a b => cases w1 with
      | mk c d =>
        have := sq_nonneg a
        have := sq_nonneg b
        have := sq_nonneg c
        have := sq_nonneg d
        simp only [GM2.hform, GM2.scalar, GaussInt.mul, GaussInt.conj, gadd]
        ck_ring)
""",
    "M24_single_kraus_scalar_three": """
example (H : ∀ (c : GaussInt) (d : Int), d ≠ 0 →
    GM2.mul (GM2.adj (GM2.smul c hMat)) (GM2.smul c hMat) ≠ GM2.scalar (3 * d * d)) : False :=
  H ⟨1, 0⟩ 1 (by decide) (by decide)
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
class ExactChannelKernelMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        self.assertGreaterEqual(len(MUTATIONS), 24)
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        marker = "end " + OUTER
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
            path = tmp / "ExactChannelKernelMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
