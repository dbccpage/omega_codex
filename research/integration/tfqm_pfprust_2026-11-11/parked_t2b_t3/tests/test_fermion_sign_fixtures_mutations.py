"""Statement mutations of FermionSignFixtures that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module has no imports; each copy is compiled with `lake env lean`, so the module
itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample; all refutations are appended to the unmutated module and must
  compile with no `sorry`. This shows the mutated statement is false, independently of
  why the mutated proof script stops.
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
SOURCE = ROOT / "lean4/WitnessedDifference/FermionSignFixtures.lean"
NAMESPACE = "WitnessedDifference.FermionSignFixtures"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_min_poly_wrong_root": (
        "(fun a b => ent hMat a b - 2 * kd a b) i j = 0 := by",
        "(fun a b => ent hMat a b - 3 * kd a b) i j = 0 := by",
        "h_min_poly", "decide"),
    "M2_transfer_made_sign_free": (
        "  [[3, 2, -2], [2, 3, 2], [-2, 2, 3]]",
        "  [[3, 2, 2], [2, 3, 2], [2, 2, 3]]",
        "t_eq", "decide"),
    "M3_census_count_wrong": (
        "(pathWeights.filter (· == 12)).length = 18 ∧",
        "(pathWeights.filter (· == 12)).length = 17 ∧",
        "path_census", "decide"),
    "M4_negative_paths_two_moves": (
        "weight a b c < 0 ↔ (a ≠ b ∧ b ≠ c ∧ a ≠ c) := by",
        "weight a b c < 0 ↔ (a ≠ b ∧ b ≠ c) := by",
        "weight_neg_iff_three_cycle", "decide"),
    "M5_euler_sum_wrong": (
        "    pathWeights.sum = 249 ∧",
        "    pathWeights.sum = 250 ∧",
        "euler_trace", "decide"),
    "M6_no_map_drops_sign_reversal": (
        "    (hs : ∀ p, pw p < 0 → 0 < pw (f p)) : False :=",
        "    : False :=",
        "no_sign_reversing_weight_map", "refute"),
    "M7_no_map_drops_weight_preservation": (
        "    (hw : ∀ p, pw p < 0 → (pw (f p)).natAbs = (pw p).natAbs)\n",
        "",
        "no_sign_reversing_weight_map", "refute"),
    "M8_cancels_without_meron": (
        "theorem meron_orbit_cancels (fs : List Bool) (h : true ∈ fs)",
        "theorem meron_orbit_cancels (fs : List Bool) (h : false ∈ fs)",
        "meron_orbit_cancels", "refute"),
    "M9_zero_meron_drops_hypothesis": (
        "theorem zero_meron_orbit (fs : List Bool) (h : ∀ b ∈ fs, b = false) :",
        "theorem zero_meron_orbit (fs : List Bool) :",
        "zero_meron_orbit", "refute"),
    "M10_factor_sign_flipped": (
        "theorem orbit_sum_eq_prod (fs : List Bool) : orbitSum fs = (fs.map fun b => 1 + eps b).prod",
        "theorem orbit_sum_eq_prod (fs : List Bool) : orbitSum fs = (fs.map fun b => 1 - eps b).prod",
        "orbit_sum_eq_prod", "refute"),
    "M11_unequal_weights_cancel": (
        "(List.zipWith (fun w m => w * charProd [true] m) [2, 1] (masks 1)).sum = 1 := by decide",
        "(List.zipWith (fun w m => w * charProd [true] m) [2, 1] (masks 1)).sum = 0 := by decide",
        "unequal_weights_do_not_cancel", "decide"),
    "M12_character_law_with_union": (
        "charProd fs (List.zipWith (· != ·) m m') = charProd fs m * charProd fs m'",
        "charProd fs (List.zipWith (· || ·) m m') = charProd fs m * charProd fs m'",
        "charProd_xor", "refute"),
    "M13_mask_count_linear": (
        "theorem masks_length (n : Nat) : (masks n).length = 2 ^ n := by",
        "theorem masks_length (n : Nat) : (masks n).length = n + 1 := by",
        "masks_length", "refute"),
    "M14_eigenvalue_wrong": (
        "  | 2 => 2\n",
        "  | 2 => 1\n",
        "h_eigenbasis", "decide"),
    "M15_cycle_unfrustrated": (
        "(-ent hMat 0 1) * (-ent hMat 1 2) * (-ent hMat 2 0) = -1 := by",
        "(-ent hMat 0 1) * (-ent hMat 1 2) * (-ent hMat 2 0) = 1 := by",
        "three_cycle_frustrated", "decide"),
    "M16_character_law_drops_length": (
        "theorem charProd_xor (fs m m' : List Bool) (h : m.length = fs.length)\n    (h' :",
        "theorem charProd_xor (fs m m' : List Bool)\n    (h' :",
        "charProd_xor", "refute"),
    "M17_masks_listed_twice": (
        "theorem masks_nodup (n : Nat) : (masks n).Nodup := by",
        "theorem masks_nodup (n : Nat) : (masks n ++ masks n).Nodup := by",
        "masks_nodup", "refute"),
    "M18_masks_membership_shorter": (
        "theorem mem_masks_iff : ∀ (n : Nat) (m : List Bool), m ∈ masks n ↔ m.length = n",
        "theorem mem_masks_iff : ∀ (n : Nat) (m : List Bool), m ∈ masks n ↔ m.length ≤ n",
        "mem_masks_iff", "refute"),
    "M19_trace_conjunct_wrong": (
        "(fun i j => ent tMat i j)) 2 2 = 249 ∧",
        "(fun i j => ent tMat i j)) 2 2 = 248 ∧",
        "euler_trace", "decide"),
    "M20_compression_wrong_flag": (
        "orbitSum fs = if true ∈ fs then 0 else 2 ^ fs.length := by",
        "orbitSum fs = if false ∈ fs then 0 else 2 ^ fs.length := by",
        "compression_preserves_partition", "refute"),
    "M21_obstruction_drops_disjointness": (
        "    (hdisj : ∀ p q, w p < 0 → 0 < w q → (w q).natAbs ≠ (w p).natAbs)\n",
        "",
        "disjoint_spectra_obstructs_map", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M6_no_map_drops_sign_reversal": """
example (H : ∀ f : Fin 3 × Fin 3 × Fin 3 → Fin 3 × Fin 3 × Fin 3,
    (∀ p, pw p < 0 → (pw (f p)).natAbs = (pw p).natAbs) → False) : False :=
  H id (fun _ _ => rfl)
""",
    "M7_no_map_drops_weight_preservation": """
example (H : ∀ f : Fin 3 × Fin 3 × Fin 3 → Fin 3 × Fin 3 × Fin 3,
    (∀ p, pw p < 0 → 0 < pw (f p)) → False) : False :=
  H (fun _ => (0, 0, 0)) (fun _ _ => by decide)
""",
    "M17_masks_listed_twice": """
example (H : ∀ n : Nat, (masks n ++ masks n).Nodup) : False :=
  absurd (H 0) (by decide)
""",
    "M18_masks_membership_shorter": """
example (H : ∀ (n : Nat) (m : List Bool), m ∈ masks n ↔ m.length ≤ n) : False :=
  absurd ((H 1 []).2 (by decide)) (by decide)
""",
    "M20_compression_wrong_flag": """
example (H : ∀ fs : List Bool, orbitSum fs = if false ∈ fs then 0 else 2 ^ fs.length) :
    False :=
  absurd (H [false]) (by decide)
""",
    "M21_obstruction_drops_disjointness": """
example (H : ∀ {P : Type} (w : P → Int) (f : P → P) (p : P), w p < 0 →
    (w (f p)).natAbs = (w p).natAbs → 0 < w (f p) → False) : False :=
  H (fun b : Bool => if b then (1 : Int) else -1) not false (by decide) (by decide) (by decide)
""",
    "M8_cancels_without_meron": """
example (H : ∀ fs : List Bool, false ∈ fs → orbitSum fs = 0) : False :=
  absurd (H [false] (List.mem_singleton.2 rfl)) (by decide)
""",
    "M9_zero_meron_drops_hypothesis": """
example (H : ∀ fs : List Bool, orbitSum fs = 2 ^ fs.length) : False :=
  absurd (H [true]) (by decide)
""",
    "M10_factor_sign_flipped": """
example (H : ∀ fs : List Bool, orbitSum fs = (fs.map fun b => 1 - eps b).prod) : False :=
  absurd (H [false]) (by decide)
""",
    "M12_character_law_with_union": """
example (H : ∀ fs m m' : List Bool, m.length = fs.length → m'.length = fs.length →
    charProd fs (List.zipWith (· || ·) m m') = charProd fs m * charProd fs m') : False :=
  absurd (H [true] [true] [true] rfl rfl) (by decide)
""",
    "M16_character_law_drops_length": """
example (H : ∀ fs m m' : List Bool, m'.length = fs.length →
    charProd fs (List.zipWith (· != ·) m m') = charProd fs m * charProd fs m') : False :=
  absurd (H [true] [] [true] rfl) (by decide)
""",
    "M13_mask_count_linear": """
example (H : ∀ n : Nat, (masks n).length = n + 1) : False :=
  absurd (H 2) (by decide)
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
class FermionSignFixturesMutationTests(unittest.TestCase):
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
        marker = "end " + NAMESPACE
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
            path = tmp / "FermionSignFixturesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
