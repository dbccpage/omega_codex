"""Statement mutations of OddPrimeMubs that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports RelativePhaseWitness, PauliStrings and AmplitudeBridge; each copy is
compiled with `lake env lean`, so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample; all refutations are appended to the unmutated module and must
  compile with no `sorry`. This shows the mutated statement is false, independently of
  why the mutated proof script stops.

To keep the run short, a mutant is compiled on a copy of the module cut after the
section that contains the mutation (the sections are marked `/-! ## n.`); later sections
only use earlier ones.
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
SOURCE = ROOT / "lean4/WitnessedDifference/OddPrimeMubs.lean"
END = "end WitnessedDifference.OddPrimeMubs"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_gaussian_conjugation_on_eisenstein": (
        "def eConj (z : Eis) : Eis := (z.1 - z.2, -z.2)",
        "def eConj (z : Eis) : Eis := (z.1, -z.2)",
        "eConj_eMul", "refute"),
    "M2_sixth_root_for_cube_root": (
        "  | 1 => (0, 1)\n",
        "  | 1 => (1, 1)\n",
        "w3_table", "decide"),
    "M3_conjugation_fixes_roots": (
        "theorem w3_conj (k : Nat) : eConj (w3 k) = w3 (2 * k) := by",
        "theorem w3_conj (k : Nat) : eConj (w3 k) = w3 k := by",
        "w3_conj", "refute"),
    "M4_weil_sum_drops_nonzero_quadratic": (
        "theorem weil_sum_q3 : ∀ c d : Fin 3, c ≠ 0 →\n",
        "theorem weil_sum_q3 : ∀ c d : Fin 3,\n",
        "weil_sum_q3", "decide"),
    "M5_gauss_square_positive": (
        "eMul (gsum3 1 0) (gsum3 1 0) = (-3, 0) ∧",
        "eMul (gsum3 1 0) (gsum3 1 0) = (3, 0) ∧",
        "gauss_g3", "decide"),
    "M6_char_two_weil_holds": (
        "∀ d : Fin 2, gsum2 1 d.val * gsum2 1 d.val ≠ 2 := by",
        "∀ d : Fin 2, gsum2 1 d.val * gsum2 1 d.val = 2 := by",
        "char_two_gauss_fails", "decide"),
    "M7_linear_phases_only": (
        "w3 (a * x.val * x.val + k.val * x.val)",
        "w3 (a * x.val + k.val * x.val)",
        "qutrit_unbiased", "decide"),
    "M8_chirp_norm_nine": (
        "def nrm3 (b : Fin 4) : Int := if b = 0 then 1 else 3",
        "def nrm3 (b : Fin 4) : Int := if b = 0 then 1 else 9",
        "qutrit_orthogonal", "decide"),
    "M9_overlap_one_half": (
        "    3 * eNorm (ip3 (qvec b j) (qvec c k)) = nrm3 b * nrm3 c := by",
        "    2 * eNorm (ip3 (qvec b j) (qvec c k)) = nrm3 b * nrm3 c := by",
        "qutrit_unbiased", "decide"),
    "M10_gauss_sum_quadratic_sign": (
        "gsum3 (a' - a).val (k - j).val := by",
        "gsum3 (a - a').val (k - j).val := by",
        "qutrit_cross_is_gauss_sum", "decide"),
    "M11_cross_basis_gram_zero": (
        "  if b = c then (if j = k then 3 else 0) else 1\n",
        "  if b = c then (if j = k then 3 else 0) else 0\n",
        "ptr_table", "decide"),
    "M12_inversion_drops_normalisation": (
        "theorem mub_inversion (N : Int) (p : Fin 4 → Fin 3 → Int) (hp : ∀ b, sum3 (p b) = 3 * N)\n",
        "theorem mub_inversion (N : Int) (p : Fin 4 → Fin 3 → Int)\n",
        "mub_inversion", "refute"),
    "M13_inversion_identity_term_unscaled": (
        "    (c : Fin 4) (k : Fin 3) : recon p c k - 9 * N = 3 * p c k := by",
        "    (c : Fin 4) (k : Fin 3) : recon p c k - 9 = 3 * p c k := by",
        "mub_inversion", "refute"),
    "M14_pseudo_density_purity_one": (
        "(pick j0 j1 j2 j3 b) b (pick j0 j1 j2 j3 b)) + 9 = 9 := by",
        "(pick j0 j1 j2 j3 b) b (pick j0 j1 j2 j3 b)) + 9 = 3 := by",
        "pseudo_density_identity", "decide"),
    "M15_isotropy_drops_positive_modulus": (
        "theorem line_isotropic (p : Nat) (hp : 0 < p) (d : Option Nat) (u v : Nat × Nat)",
        "theorem line_isotropic (p : Nat) (d : Option Nat) (u v : Nat × Nat)",
        "line_isotropic", "refute"),
    "M16_partition_at_nine": (
        "theorem ray_partition_7 : RayPartition 7 := by decide",
        "theorem ray_partition_7 : RayPartition 9 := by decide",
        "ray_partition_7", "decide"),
    "M17_bundle_bound_drops_dimension": (
        "theorem bundle_count_bound (d k : Nat) (hd : 2 ≤ d) (h : k * (d - 1) ≤ d * d - 1) :",
        "theorem bundle_count_bound (d k : Nat) (h : k * (d - 1) ≤ d * d - 1) :",
        "bundle_count_bound", "refute"),
    "M18_bundle_bound_tightened": (
        "    k ≤ d + 1 := by",
        "    k ≤ d := by",
        "bundle_count_bound", "refute"),
    "M19_line_entry_anticommutes": (
        "  | ⟨3, _⟩ => [(false, true, true, false), (true, false, true, true)",
        "  | ⟨3, _⟩ => [(false, true, true, true), (true, false, true, true)",
        "d4_lines_isotropic", "decide"),
    "M20_maximality_drops_commutation": (
        "    ∀ b, ∀ u ∈ nzLabs, (∀ v ∈ d4line b, spL u v = false) → u ∈ d4line b := by",
        "    ∀ b, ∀ u ∈ nzLabs, u ∈ d4line b := by",
        "d4_lines_maximal", "decide"),
    "M21_triple_closure_drops_distinctness": (
        "    (u ≠ v ∧ w ≠ u ∧ w ≠ v ∧ spL u v = false",
        "    (u ≠ v ∧ w ≠ u ∧ spL u v = false",
        "isotropic_triple_closed", "decide"),
    "M22_vector_entry_wrong": (
        "  | ⟨3, _⟩, ⟨0, _⟩ => mk4 gOne gOne gImag gNegImag",
        "  | ⟨3, _⟩, ⟨0, _⟩ => mk4 gOne gOne gImag gImag",
        "d4_eigenvectors", "decide"),
    "M23_d4_overlap_one_half": (
        "    4 * gnorm (ip4 (d4vec b j) (d4vec c k)) = nrm4 b * nrm4 c := by",
        "    2 * gnorm (ip4 (d4vec b j) (d4vec c k)) = nrm4 b * nrm4 c := by",
        "d4_unbiased", "decide"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M1_gaussian_conjugation_on_eisenstein": """
example (H : ∀ z w : Eis, (fun u : Eis => ((u.1, -u.2) : Eis)) (eMul z w) =
    eMul ((fun u : Eis => ((u.1, -u.2) : Eis)) z) ((fun u : Eis => ((u.1, -u.2) : Eis)) w)) :
    False :=
  absurd (H (0, 1) (0, 1)) (by decide)
""",
    "M3_conjugation_fixes_roots": """
example (H : ∀ k : Nat, eConj (w3 k) = w3 k) : False := absurd (H 1) (by decide)
""",
    "M12_inversion_drops_normalisation": """
example (H : ∀ (N : Int) (p : Fin 4 → Fin 3 → Int) (c : Fin 4) (k : Fin 3),
    recon p c k - 9 * N = 3 * p c k) : False :=
  absurd (H 1 (fun _ _ => 0) 0 0) (by decide)
""",
    "M13_inversion_identity_term_unscaled": """
example (H : ∀ (N : Int) (p : Fin 4 → Fin 3 → Int) (hp : ∀ b, sum3 (p b) = 3 * N) (c : Fin 4)
    (k : Fin 3), recon p c k - 9 = 3 * p c k) : False := by
  have hp : ∀ b, sum3 ((fun (_ : Fin 4) (_ : Fin 3) => (2 : Int)) b) = 3 * 2 := by decide
  exact absurd (H 2 (fun (_ : Fin 4) (_ : Fin 3) => (2 : Int)) hp 0 0) (by decide)
""",
    "M15_isotropy_drops_positive_modulus": """
example (H : ∀ (p : Nat) (d : Option Nat) (u v : Nat × Nat),
    onLine p d u → onLine p d v → sympl p u v = 0) : False :=
  absurd (H 0 (some 1) (1, 1) (2, 2) (by decide) (by decide)) (by decide)
""",
    "M17_bundle_bound_drops_dimension": """
example (H : ∀ d k : Nat, k * (d - 1) ≤ d * d - 1 → k ≤ d + 1) : False :=
  absurd (H 1 5 (by decide)) (by decide)
""",
    "M18_bundle_bound_tightened": """
example (H : ∀ d k : Nat, 2 ≤ d → k * (d - 1) ≤ d * d - 1 → k ≤ d) : False :=
  absurd (H 2 3 (by decide) (by decide)) (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|@\[reducible\] def)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
SECTION = "\n/-! ## "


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


def cut_after_section(text, position):
    """The module up to the section header that follows `position`, closed again."""
    nxt = text.find(SECTION, position)
    if nxt < 0:
        return text
    return text[:nxt] + "\n\n" + END + "\n"


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class OddPrimeMubsMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_every_refute_mutation_has_a_refutation(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_refutations_compile(self):
        self.assertEqual(self.original.count(END), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(END, block + "\n" + END, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        for label, (old, _new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
        texts = {}
        for label, (old, new, _decl, _kind) in MUTATIONS.items():
            pos = self.original.index(old)
            mutated = self.original.replace(old, new, 1)
            texts[label] = cut_after_section(mutated, pos)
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
                    self.assertIn("`decide`", line, label)
                    self.assertIn("that the proposition", line, label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "OddPrimeMubsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
