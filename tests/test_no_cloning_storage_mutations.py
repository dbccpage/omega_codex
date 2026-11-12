"""Statement mutations of NoCloningStorage that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports GaussianIntQuantumReadout; each copy is compiled with `lake env lean`,
so the module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how
its falsity is shown:
* "decide": the first error is a `decide` failure in that declaration, so the kernel
  evaluated the mutated finite statement to false.
* "refute": REFUTATIONS holds `example (H : <mutated statement, quantified>) : False`
  with a counterexample from a fixture; all refutations are appended to the unmutated
  module and must compile with no `sorry`. This shows the mutated statement is false,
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
SOURCE = ROOT / "lean4/WitnessedDifference/NoCloningStorage.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_pair_overlap_wrong": (
        "    ip psi50 phi34 = ⟨15, 0⟩ ∧",
        "    ip psi50 phi34 = ⟨16, 0⟩ ∧",
        "pair_50_34_values", "decide"),
    "M2_census_legacy_thirteen": (
        "    ((List.range 64).filter subsetOK).length = 10 ∧",
        "    ((List.range 64).filter subsetOK).length = 13 ∧",
        "six_state_census", "decide"),
    "M3_z_storage_survivals_all_one": (
        "surv zStorage .xm] = [4, 4, 2, 2] ∧",
        "surv zStorage .xm] = [4, 4, 4, 4] ∧",
        "z_storage_attains", "decide"),
    "M4_rotated_total_wrong": (
        "    total rotatedStorage = 12 * 10 * 10 ∧",
        "    total rotatedStorage = 13 * 10 * 10 ∧",
        "rotated_storage_attains", "decide"),
    "M5_y_slacks_zero": (
        "    yStorage.map (blochSlack 2) = [4, 4] := by",
        "    yStorage.map (blochSlack 2) = [0, 0] := by",
        "y_storage_margin", "decide"),
    "M6_bound_five_eighths": (
        "    total L ≤ 6 * E * traceSum L := by",
        "    total L ≤ 5 * E * traceSum L := by",
        "storage_bound", "refute"),
    "M7_bound_drops_positivity": (
        "(hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :\n"
        "    total L ≤ 6",
        "(hσ : ∀ l ∈ L, l.qa + l.qd = E) :\n    total L ≤ 6",
        "storage_bound", "refute"),
    "M8_bound_drops_effect_positivity_only": (
        "(hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :\n    total L ≤ 6",
        "(hpos : ∀ l ∈ L, PrepPSD l) :\n    total L ≤ 6",
        "storage_bound", "refute"),
    "M9_bound_drops_preparation_trace": (
        "    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :\n"
        "    total L ≤ 6",
        "    (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :\n    total L ≤ 6",
        "storage_bound", "refute"),
    "M10_pair_drops_length": (
        "theorem no_cloning_pair (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)",
        "theorem no_cloning_pair (ψ φ e : GVec) (U : GVec → GVec)",
        "no_cloning_pair", "refute"),
    "M11_pair_drops_first_clone": (
        "    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ) :\n"
        "    ip ψ φ = gzero ∨ ψ = φ := by",
        "    (hφ : U (tensor φ e) = tensor φ φ) :\n    ip ψ φ = gzero ∨ ψ = φ := by",
        "no_cloning_pair", "refute"),
    "M12_pair_only_orthogonal": (
        "    ip ψ φ = gzero ∨ ψ = φ := by",
        "    ip ψ φ = gzero := by",
        "no_cloning_pair", "refute"),
    "M13_gram_cases_drops_equal": (
        "(h : gmul z z = gmul z m) : z = gzero ∨ z = m := by",
        "(h : gmul z z = gmul z m) : z = gzero := by",
        "gram_cases", "refute"),
    "M14_endpoint_drops_nonneg": (
        "theorem le_square_endpoint (p q : Int) (h0 : 0 ≤ p) (h1 : p ≤ q)",
        "theorem le_square_endpoint (p q : Int) (h1 : p ≤ q)",
        "le_square_endpoint", "refute"),
    "M15_copy_drops_additivity": (
        "theorem additive_copy_forced (L : V4 → V4) (hadd : ∀ u v, L (V4.add u v) = V4.add (L u) (L v))\n",
        "theorem additive_copy_forced (L : V4 → V4)\n",
        "additive_copy_forced", "refute"),
    "M16_xz_cloner_three_states": (
        "    ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s) := by",
        "    ∀ s : XZ, s ≠ .xm → Φ (proj2 s) = kron (proj2 s) (proj2 s) := by",
        "no_additive_xz_cloner", "refute"),
    "M17_slack_drops_effect_positivity": (
        "theorem slack_nonneg (E : Int) (l : Letter) (hF : EffectPSD l) (hσ : PrepPSD l)",
        "theorem slack_nonneg (E : Int) (l : Letter) (hσ : PrepPSD l)",
        "slack_nonneg", "refute"),
    "M18_identity_drops_trace_positive": (
        "(hE : 0 < E)\n    (htr : 0 < traceSum L) (hσ",
        "(hE : 0 < E)\n    (hσ",
        "identity_storage_not_classical", "refute"),
    "M19_gram_drops_length": (
        "theorem no_cloning_gram (ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)",
        "theorem no_cloning_gram (ψ φ e : GVec) (U : GVec → GVec)",
        "no_cloning_gram", "refute"),
    "M20_scalar_drops_diagonal_gram": (
        "    (α β : GaussianInt) (he : ip e e ≠ gzero)\n"
        "    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],\n"
        "      ip (U x) (U y) = ip x y)",
        "    (α β : GaussianInt) (he : ip e e ≠ gzero)\n"
        "    (hU : ip (U (tensor ψ e)) (U (tensor φ e)) = ip (tensor ψ e) (tensor φ e))",
        "no_cloning_up_to_scalar", "refute"),
    "M21_minus_projector_wrong": (
        "  | .xm => ⟨1, -1, -1, 1⟩",
        "  | .xm => ⟨1, -1, -1, 2⟩",
        "xz_completeness_and_clone_defect", "decide"),
    "M22_gap_identity_factor_three": (
        "    6 * E * traceSum L - total L = 2 * slackSum E L := by",
        "    6 * E * traceSum L - total L = 3 * slackSum E L := by",
        "storage_gap_identity", "refute"),
    "M23_bound_drops_preparation_positivity_only": (
        "(hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l) :\n    total L ≤ 6",
        "(hpos : ∀ l ∈ L, EffectPSD l) :\n    total L ≤ 6",
        "storage_bound", "refute"),
    "M24_pair_drops_gram": (
        "    (hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],\n"
        "      ip (U x) (U y) = ip x y)\n    (hψ : U (tensor ψ e) = tensor ψ ψ)",
        "    (hψ : U (tensor ψ e) = tensor ψ ψ)",
        "no_cloning_pair", "refute"),
    "M25_xz_cloner_drops_additivity": (
        "    (∀ A B, Φ (M2.add A B) = M4.add (Φ A) (Φ B)) ∧\n"
        "    ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s) := by",
        "    ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s) := by",
        "no_additive_xz_cloner", "refute"),
    "M26_slack_drops_determinant_only": (
        "(hF : EffectPSD l) (hσ : PrepPSD l)",
        "(hF : 0 ≤ l.a ∧ 0 ≤ l.d) (hσ : PrepPSD l)",
        "slack_nonneg", "refute"),
    "M27_scalar_drops_nonzero_blank": (
        "    (α β : GaussianInt) (he : ip e e ≠ gzero)\n",
        "    (α β : GaussianInt)\n",
        "no_cloning_up_to_scalar", "refute"),
}

PAIR = """(ψ φ e : GVec) (hlen : ψ.length = φ.length) (U : GVec → GVec)"""
GRAM = """(hU : ∀ x ∈ [tensor ψ e, tensor φ e], ∀ y ∈ [tensor ψ e, tensor φ e],
      ip (U x) (U y) = ip x y)"""

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M6_bound_five_eighths": """
example (H : ∀ (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l),
    total L ≤ 5 * E * traceSum L) : False :=
  absurd (H zStorage 1 (by decide) (by decide)) (by decide)
""",
    "M7_bound_drops_positivity": """
example (H : ∀ (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E), total L ≤ 6 * E * traceSum L) : False :=
  absurd (H badEffect 2 (by decide)) (by decide)
""",
    "M8_bound_drops_effect_positivity_only": """
example (H : ∀ (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, PrepPSD l),
    total L ≤ 6 * E * traceSum L) : False :=
  absurd (H badEffect 2 (by decide) (by decide)) (by decide)
""",
    "M9_bound_drops_preparation_trace": """
example (H : ∀ (L : List Letter) (E : Int)
    (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l), total L ≤ 6 * E * traceSum L) : False :=
  absurd (H mixedTrace 1 (by decide)) (by decide)
""",
    "M23_bound_drops_preparation_positivity_only": """
example (H : ∀ (L : List Letter) (E : Int)
    (hσ : ∀ l ∈ L, l.qa + l.qd = E) (hpos : ∀ l ∈ L, EffectPSD l),
    total L ≤ 6 * E * traceSum L) : False :=
  absurd (H badPrep 1 (by decide) (by decide)) (by decide)
""",
    "M10_pair_drops_length": """
example (H : ∀ (ψ φ e : GVec) (U : GVec → GVec)
    """ + GRAM + """
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ),
    ip ψ φ = gzero ∨ ψ = φ) : False := by
  have h := H [⟨1, 0⟩] [⟨1, 0⟩, ⟨0, 0⟩] [⟨1, 0⟩]
    (fun x => if x = [⟨1, 0⟩] then [⟨1, 0⟩] else [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩])
    (by decide) (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
""",
    "M11_pair_drops_first_clone": """
example (H : ∀ """ + PAIR + """
    """ + GRAM + """
    (hφ : U (tensor φ e) = tensor φ φ), ip ψ φ = gzero ∨ ψ = φ) : False := by
  have h := H psi50 phi34 psi50 rfl
    (fun x => if x = tensor phi34 psi50 then tensor phi34 phi34
      else [⟨15, 0⟩, ⟨20, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩])
    (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
""",
    "M12_pair_only_orthogonal": """
example (H : ∀ """ + PAIR + """
    """ + GRAM + """
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ),
    ip ψ φ = gzero) : False :=
  absurd (H ket0 ket0 ket0 rfl (fun x => x) (fun _ _ _ _ => rfl) rfl rfl) (by decide)
""",
    "M24_pair_drops_gram": """
example (H : ∀ """ + PAIR + """
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ),
    ip ψ φ = gzero ∨ ψ = φ) : False := by
  have h := H psi50 phi34 psi50 rfl
    (fun x => if x = tensor psi50 psi50 then tensor psi50 psi50 else tensor phi34 phi34)
    (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
""",
    "M13_gram_cases_drops_equal": """
example (H : ∀ {z m : GaussianInt} (h : gmul z z = gmul z m), z = gzero) : False :=
  absurd (H (z := gone) (m := gone) rfl) (by decide)
""",
    "M14_endpoint_drops_nonneg": """
example (H : ∀ (p q : Int) (h1 : p ≤ q) (h : p * q ≤ p * p), p = 0 ∨ p = q) : False := by
  rcases H (-1) 0 (by decide) (by decide) with h | h <;> exact absurd h (by decide)
""",
    "M15_copy_drops_additivity": """
example (H : ∀ (L : V4 → V4) (h0 : L ket00 = ket00) (h1 : L ket10 = ket11),
    L plusBlank = ⟨1, 0, 0, 1⟩ ∧ ∀ c : Int, L plusBlank ≠ V4.scale c plusPlus) : False :=
  absurd (H (fun u => if u = ket10 then ket11 else if u = ket00 then ket00 else plusPlus)
    (by decide) (by decide)).1 (by decide)
""",
    "M16_xz_cloner_three_states": """
example (H : ¬ ∃ Φ : M2 → M4,
    (∀ A B, Φ (M2.add A B) = M4.add (Φ A) (Φ B)) ∧
    ∀ s : XZ, s ≠ .xm → Φ (proj2 s) = kron (proj2 s) (proj2 s)) : False :=
  H ⟨clone3, three_states_clonable.1, fun s hs => by
    cases s with
    | zp => exact three_states_clonable.2.1
    | zm => exact three_states_clonable.2.2.1
    | xp => exact three_states_clonable.2.2.2.1
    | xm => exact absurd rfl hs⟩
""",
    "M25_xz_cloner_drops_additivity": """
example (H : ¬ ∃ Φ : M2 → M4, ∀ s : XZ, Φ (proj2 s) = kron (proj2 s) (proj2 s)) : False :=
  H ⟨fun A => kron A A, fun _ => rfl⟩
""",
    "M17_slack_drops_effect_positivity": """
example (H : ∀ (E : Int) (l : Letter) (hσ : PrepPSD l) (hE : l.qa + l.qd = E),
    0 ≤ blochSlack E l) : False :=
  absurd (H 2 ⟨0, 0, 1, 0, 1, 1, 1, 0⟩ (by decide) rfl) (by decide)
""",
    "M26_slack_drops_determinant_only": """
example (H : ∀ (E : Int) (l : Letter) (hF : 0 ≤ l.a ∧ 0 ≤ l.d) (hσ : PrepPSD l)
    (hE : l.qa + l.qd = E), 0 ≤ blochSlack E l) : False :=
  absurd (H 2 ⟨0, 0, 1, 0, 1, 1, 1, 0⟩ (by decide) (by decide) rfl) (by decide)
""",
    "M18_identity_drops_trace_positive": """
example (H : ∀ (L : List Letter) (E : Int) (hE : 0 < E) (hσ : ∀ l ∈ L, l.qa + l.qd = E)
    (hpos : ∀ l ∈ L, EffectPSD l ∧ PrepPSD l), total L ≠ 8 * E * traceSum L) : False :=
  H [] 1 (by decide) (by decide) (by decide) (by decide)
""",
    "M19_gram_drops_length": """
example (H : ∀ (ψ φ e : GVec) (U : GVec → GVec)
    (hU : ip (U (tensor ψ e)) (U (tensor φ e)) = ip (tensor ψ e) (tensor φ e))
    (hψ : U (tensor ψ e) = tensor ψ ψ) (hφ : U (tensor φ e) = tensor φ φ),
    gmul (ip ψ φ) (ip ψ φ) = gmul (ip ψ φ) (ip e e)) : False := by
  have h := H [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩]
    (fun x => if x = tensor [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩]
      then tensor [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩]
      else tensor [⟨1, 0⟩, ⟨1, 0⟩] [⟨1, 0⟩, ⟨1, 0⟩])
    (by decide) (by decide) (by decide)
  exact absurd h (by decide)
""",
    "M20_scalar_drops_diagonal_gram": """
example (H : ∀ """ + PAIR + """
    (α β : GaussianInt) (he : ip e e ≠ gzero)
    (hU : ip (U (tensor ψ e)) (U (tensor φ e)) = ip (tensor ψ e) (tensor φ e))
    (hψ : U (tensor ψ e) = smul α (tensor ψ ψ)) (hφ : U (tensor φ e) = smul β (tensor φ φ)),
    gnorm (ip ψ φ) = 0 ∨ gnorm (ip ψ φ) = (ip ψ ψ).re * (ip φ φ).re) : False := by
  have h := H psi50 phi34 [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩] rfl
    (fun x => if x = tensor psi50 [⟨1, 0⟩, ⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩]
      then smul gone (tensor psi50 psi50) else smul gone (tensor phi34 phi34))
    gone gone (by decide) (by decide) (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
""",
    "M27_scalar_drops_nonzero_blank": """
example (H : ∀ """ + PAIR + """
    (α β : GaussianInt)
    """ + GRAM + """
    (hψ : U (tensor ψ e) = smul α (tensor ψ ψ)) (hφ : U (tensor φ e) = smul β (tensor φ φ)),
    gnorm (ip ψ φ) = 0 ∨ gnorm (ip ψ φ) = (ip ψ ψ).re * (ip φ φ).re) : False := by
  have h := H psi50 phi34 [] rfl (fun _ => smul gzero (tensor psi50 psi50)) gzero gzero
    (by decide) (by decide) (by decide)
  rcases h with h | h <;> exact absurd h (by decide)
""",
    "M22_gap_identity_factor_three": """
example (H : ∀ (L : List Letter) (E : Int) (hσ : ∀ l ∈ L, l.qa + l.qd = E),
    6 * E * traceSum L - total L = 3 * slackSum E L) : False :=
  absurd (H yStorage 2 (by decide)) (by decide)
""",
}

DECL_START = re.compile(r"^(?:theorem|def|abbrev|example|instance|structure|inductive|@\[reducible\] def)\s+(\S*)")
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
class NoCloningStorageMutationTests(unittest.TestCase):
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
        marker = "end WitnessedDifference.NoCloningStorage"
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
            path = tmp / "NoCloningStorageMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
