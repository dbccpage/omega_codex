"""Statement mutations of SmithCertificate that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports WdpBatch2; LEAN_PATH points at the library build, and the mutated
copy is compiled on its own with `lean`.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/SmithCertificate.lean"

# label: (target declaration, original text, mutated text). Every mutant is a false
# statement. A dropped hypothesis is weakened to `P ∨ True` under the same name, so the
# mutant is refuted inside its own declaration rather than failing on a missing name.
MUTATIONS = {
    "M1_witness_annihilation_weakened": ("not_in_image_mod_of_witness",
        "    (d : Int) (hann : ∀ j, j < n → d ∣ sumTo m (fun i => u i * A i j))\n"
        "    (hsep : ¬ d ∣ sumTo m (fun i => u i * z i)) : ¬ InImageMod m n A d z := by",
        "    (d : Int) (hann : ∀ j, j < n → d ∣ sumTo m (fun i => u i * A i j) ∨ True)\n"
        "    (hsep : ¬ d ∣ sumTo m (fun i => u i * z i)) : ¬ InImageMod m n A d z := by"),
    "M2_certificate_left_inverse_weakened": ("image_iff_diag_image",
        "  left : ∀ i, i < m → ∀ j, j < m → mul m L U i j = idm i j\n",
        "  left : ∀ i, i < m → ∀ j, j < m → mul m L U i j = idm i j ∨ True\n"),
    "M3_diag_rows_past_last_column": ("diag_image_iff",
        "InImage m n D c ↔ ∀ i, i < m → dval n D i ∣ c i := by",
        "InImage m n D c ↔ ∀ i, i < m → D i i ∣ c i := by"),
    "M4_rp2_last_factor_one": ("rp2_invariant_factors",
        "(∀ i, i < 9 → dval 15 (tbl rp2D) i = 1) ∧ dval 15 (tbl rp2D) 9 = 2 := by decide",
        "(∀ i, i < 9 → dval 15 (tbl rp2D) i = 1) ∧ dval 15 (tbl rp2D) 9 = 1 := by decide"),
    "M5_rp2_smith_form_without_torsion": ("rp2_snf_cert",
        "[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0] ]",
        "[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ]"),
    "M6_rp2_h2_wrong_row": ("rp2_h2_criterion",
        "InImage 10 15 (tbl rp2Delta1Table) z ↔ 2 ∣ mv 10 (tbl rp2U) z 9 := by",
        "InImage 10 15 (tbl rp2Delta1Table) z ↔ 2 ∣ mv 10 (tbl rp2U) z 8 := by"),
    "M7_z4_bockstein_nonzero": ("cell_bockstein_values",
        "bock 1 (tr (tbl moore4D2)) (fun _ => 1) 0 = 0 := by decide",
        "bock 1 (tr (tbl moore4D2)) (fun _ => 1) 0 = 1 := by decide"),
    "M8_klein_h1_drops_free_row": ("klein_cell_h1",
        "InImage 2 1 (tbl kleinCellD2) z ↔ z 0 = 0 ∧ 2 ∣ z 1 := by",
        "InImage 2 1 (tbl kleinCellD2) z ↔ 2 ∣ z 1 := by"),
    "M9_klein_z4_count": ("flat_class_counts",
        "flatCount 4 2 1 kleinCellD2 = 8",
        "flatCount 4 2 1 kleinCellD2 = 4"),
    "M10_bockstein_shift_nilpotence_weakened": ("bockstein_representative_shift",
        "    (hcx : ∀ f, f < F → ∀ v, v < V → mul E δ1 δ0 f v = 0)\n",
        "    (hcx : ∀ f, f < F → ∀ v, v < V → mul E δ1 δ0 f v = 0 ∨ True)\n"),
    "M11_rank_split_drops_scale": ("rank_split_identity",
        "    ∀ i, i < r → ∀ j, j < r → mul n (mul m L M) R i j = a * b * idm i j := by",
        "    ∀ i, i < r → ∀ j, j < r → mul n (mul m L M) R i j = a * idm i j := by"),
    "M12_odd_weight_column_parity_weakened": ("odd_weight_not_coboundary_mod2",
        "    (hcol : ∀ e, e < E → 2 ∣ sumTo F (fun f => δ f e))\n",
        "    (hcol : ∀ e, e < E → 2 ∣ sumTo F (fun f => δ f e) ∨ True)\n"),
    "M13_moore3_table_replaced_by_degree_4": ("moore3_invisible_mod2",
        "(∀ c : Int, 2 ∣ mv 1 (tr (tbl moore3D2)) (fun _ => c) 0 → 2 ∣ c)",
        "(∀ c : Int, 2 ∣ mv 1 (tr (tbl moore4D2)) (fun _ => c) 0 → 2 ∣ c)"),
    "M14_rp2_h1_thrice_boundary": ("rp2_h1_torsion_witness",
        "InImage 15 10 (tr (tbl rp2Delta1Table)) (fun e => 2 * loop013 e)",
        "InImage 15 10 (tr (tbl rp2Delta1Table)) (fun e => 3 * loop013 e)"),
    "M15_row_annihilates_right_inverse_weakened": ("row_annihilates",
        "    (hright : ∀ i, i < n → ∀ j, j < n → mul n V R i j = idm i j)\n"
        "    (hd : Diag m n D) (i : Nat) (hi : i < m) (j : Nat) (hj : j < n) :",
        "    (hright : ∀ i, i < n → ∀ j, j < n → mul n V R i j = idm i j ∨ True)\n"
        "    (hd : Diag m n D) (i : Nat) (hi : i < m) (j : Nat) (hj : j < n) :"),
    "M16_rp2_cocycle_edge_removed": ("rp2_bockstein_nonzero",
        "e = 6 ∨ e = 7 ∨ e = 10 ∨ e = 11 ∨ e = 13",
        "e = 6 ∨ e = 7 ∨ e = 10 ∨ e = 11"),
    "M17_loop_not_a_cycle": ("rp2_h1_torsion_witness",
        "else if e = 2 then -1 else 0",
        "else if e = 2 then 1 else 0"),
    "M18_rp2_cell_bockstein_zero": ("cell_bockstein_values",
        "bock 1 (tr (tbl rp2CellD2)) (fun _ => 1) 0 = 1",
        "bock 1 (tr (tbl rp2CellD2)) (fun _ => 1) 0 = 0"),
    "M19_witness_hypothesis_negated": ("cert_witness_not_in_image",
        "    (hd : Diag m n D) (z : Nat → Int) (i : Nat) (hi : i < m)\n"
        "    (hsep : ¬ dval n D i ∣ mv m U z i) : ¬ InImage m n A z :=",
        "    (hd : Diag m n D) (z : Nat → Int) (i : Nat) (hi : i < m)\n"
        "    (hsep : dval n D i ∣ mv m U z i) : ¬ InImage m n A z :="),
    "M20_rp2_h2_twice_e0_not_coboundary": ("rp2_h2_two_classes",
        "    ¬ InImage 10 15 (tbl rp2Delta1Table) e0 ∧\n",
        "    ¬ InImage 10 15 (tbl rp2Delta1Table) (fun i => 2 * e0 i) ∧\n"),
    "M21_divisibility_criterion_diag_weakened": ("image_iff_divisibility",
        "    (c : SnfCert m n A U L V R D) (hd : Diag m n D) (z : Nat → Int) :\n"
        "    InImage m n A z ↔ ∀ i, i < m → dval n D i ∣ mv m U z i := by",
        "    (c : SnfCert m n A U L V R D) (hd : Diag m n D ∨ True) (z : Nat → Int) :\n"
        "    InImage m n A z ↔ ∀ i, i < m → dval n D i ∣ mv m U z i := by"),
    "M22_transpose_swaps_transforms": ("cert_transpose",
        "SnfCert n m (tr A) (tr V) (tr R) (tr U) (tr L) (tr D) where",
        "SnfCert n m (tr A) (tr U) (tr R) (tr V) (tr L) (tr D) where"),
    "M23_rank_split_left_retraction_weakened": ("rank_split_identity",
        "    (hL : ∀ i, i < r → ∀ j, j < r → mul m L U i j = a * idm i j)\n",
        "    (hL : ∀ i, i < r → ∀ j, j < r → mul m L U i j = a * idm i j ∨ True)\n"),
}


NAME_ERRORS = r"unknown (identifier|constant)|invalid field|unknown declaration"
DECL = re.compile(r"^(?:private\s+)?(theorem|def|abbrev|instance|structure)\s+([^\s(:]*)")


def first_error(output):
    """Line number and text of the first error reported by Lean."""
    for row in output.splitlines():
        m = re.match(r".*?:(\d+):\d+: error(?:\([^)]*\))?: ?(.*)", row)
        if m:
            return int(m.group(1)), m.group(2)
    return None, output


def declaration_at(text, line):
    """Name of the declaration whose header is the last one at or before `line`."""
    name = None
    for k, row in enumerate(text.splitlines(), start=1):
        if k > line:
            break
        m = DECL.match(row)
        if m:
            name = m.group(2) or m.group(1)
    return name


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class SmithCertificateMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (target, old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                text = self.original.replace(old, new, 1)
                result = self._compile(text)
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                line, message = first_error(result.stdout + result.stderr)
                self.assertIsNotNone(line, label + ": no located error")
                self.assertEqual(declaration_at(text, line), target, label + ": " + message)
                self.assertNotRegex(message.lower(), NAME_ERRORS, label + ": fails on a name")

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "SmithCertificateMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
