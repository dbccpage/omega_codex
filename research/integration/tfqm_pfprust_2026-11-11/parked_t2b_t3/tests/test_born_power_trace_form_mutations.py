"""Statement mutations of BornPowerTraceForm that must fail to compile.

Each mutation changes a theorem statement, a hypothesis or a fixture value so that the
statement becomes false. A mutation that still compiles means the theorem did not carry
the content it claims. Gated like the other real-Lean mutation tests. Each copy is
compiled with `lake env lean`, so the module itself need not be a build root.

To keep the run short, each mutated copy keeps only the preamble and the numbered section
that holds the mutation (the sections share no declarations), cut at the first declaration
start after the mutated text, with the namespaces still open there closed.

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
SOURCE = ROOT / "lean4/WitnessedDifference/BornPowerTraceForm.lean"
OUTER = "WitnessedDifference.BornPowerTraceForm"

SECTOR_BINDERS = (
    "    (hsym : ∀ i j, i < n → j < n → G i j = G j i) (hA : SectorAdditive n G)\n"
    "    (hS : ∀ σ ∈ S, Invariant n G σ) (hT : Transitive n S) :\n"
    "    ∀ i j, i < n → j < n → G i j = if i = j then G 0 0 else 0 := by")

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_fermat_exponent_three": (
        "theorem three_four_five_iff (p : Nat) : 3 ^ p + 4 ^ p = 5 ^ p ↔ p = 2 := by",
        "theorem three_four_five_iff (p : Nat) : 3 ^ p + 4 ^ p = 5 ^ p ↔ p = 3 := by",
        "three_four_five_iff", "refute"),
    "M2_context_free_drops_positive_exponent": (
        "theorem shared_ray_context_free_iff (p : Nat) (hp : 1 ≤ p) :",
        "theorem shared_ray_context_free_iff (p : Nat) :",
        "shared_ray_context_free_iff", "refute"),
    "M3_quartic_frame_sum_wrong": (
        "powerDen 4 frameContext e1 = 337 ∧ 5 ^ 4",
        "powerDen 4 frameContext e1 = 336 ∧ 5 ^ 4",
        "quartic_frame_deficit", "decide"),
    "M4_quartic_sorkin_vanishes": (
        "sorkinI3 (powR 4) 1 1 1 = 36 := by decide",
        "sorkinI3 (powR 4) 1 1 1 = 0 := by decide",
        "quartic_sorkin_value", "decide"),
    "M5_sorkin_quartic_coefficient_six": (
        "      12 * (be * (a * (b * (c * (a + b + c))))) := by",
        "      6 * (be * (a * (b * (c * (a + b + c))))) := by",
        "sorkin_quadratic_quartic", "refute"),
    "M6_unit_triple_selects_square": (
        "    sorkinI3 (powR p) 1 1 1 = 0 ↔ p = 1 ∨ p = 2 := by",
        "    sorkinI3 (powR p) 1 1 1 = 0 ↔ p = 2 := by",
        "powR_unit_triple_zero_iff", "refute"),
    "M7_two_triples_drop_positive_exponent": (
        "theorem sorkin_two_triples_select_square (p : Nat) (hp : 1 ≤ p) :",
        "theorem sorkin_two_triples_select_square (p : Nat) :",
        "sorkin_two_triples_select_square", "refute"),
    "M8_first_power_drops_nonzero_scale": (
        "theorem first_power_not_born (r00 r01 r11 k : Int) (hk : k ≠ 0) :",
        "theorem first_power_not_born (r00 r01 r11 k : Int) :",
        "first_power_not_born", "refute"),
    "M9_first_power_fit_hits_s": (
        "175 * form2 14 1 0 4 3 = 25 * 124 * 14",
        "175 * form2 14 1 0 4 3 = 25 * 100 * 14",
        "first_power_fit", "decide"),
    "M10_conjugate_state_positive": (
        "¬ Sym2R.PosAt (Sym2R.conj twistRho2) ∧",
        "Sym2R.PosAt (Sym2R.conj twistRho2) ∧",
        "twist_conjugate_not_positive", "decide"),
    "M11_unit_readouts_equal": (
        "readout 1 1 vminus = 3 := by decide",
        "readout 1 1 vminus = 11 := by decide",
        "readout_unit_values", "decide"),
    "M12_galois_selects_wrong_coefficient": (
        "(∀ x, readout A B (sigma x) = readout A B x) ↔ B = 0 := by",
        "(∀ x, readout A B (sigma x) = readout A B x) ↔ A = 0 := by",
        "galois_selects_trace_form", "refute"),
    "M13_sector_drops_transitivity": (
        SECTOR_BINDERS,
        SECTOR_BINDERS.replace(" (hT : Transitive n S) :", " :"),
        "sector_form_scalar", "refute"),
    "M14_sector_drops_additivity": (
        SECTOR_BINDERS,
        SECTOR_BINDERS.replace(" (hA : SectorAdditive n G)", ""),
        "sector_form_scalar", "refute"),
    "M15_sector_drops_symmetry": (
        SECTOR_BINDERS,
        SECTOR_BINDERS.replace("    (hsym : ∀ i j, i < n → j < n → G i j = G j i) (hA",
                               "    (hA"),
        "sector_form_scalar", "refute"),
    "M16_sector_drops_invariance": (
        SECTOR_BINDERS,
        SECTOR_BINDERS.replace("    (hS : ∀ σ ∈ S, Invariant n G σ) (hT", "    (hT"),
        "sector_form_scalar", "refute"),
    "M17_trace_form_drops_additivity": (
        "theorem effect_additive_trace_form (v : Sym2 → Rat) (hv : Additive v) (E : Sym2)",
        "theorem effect_additive_trace_form (v : Sym2 → Rat) (E : Sym2)",
        "effect_additive_trace_form", "refute"),
    "M18_trace_form_drops_effect": (
        "    (hE : Effect E) : v E = pair (repr v) E := by",
        "    : v E = pair (repr v) E := by",
        "effect_additive_trace_form", "refute"),
    "M19_trace_drops_unit": (
        "theorem repr_trace (v : Sym2 → Rat) (hv : Additive v) (hu : v one = 1) :",
        "theorem repr_trace (v : Sym2 → Rat) (hv : Additive v) :",
        "repr_trace", "refute"),
    "M20_psd_drops_nonnegativity": (
        "theorem repr_psd (v : Sym2 → Rat) (hv : Additive v) (hpos : ∀ E, Effect E → 0 ≤ v E) :",
        "theorem repr_psd (v : Sym2 → Rat) (hv : Additive v) :",
        "repr_psd", "refute"),
    "M21_cubic_projector_pairs_drop_trace_one": (
        "theorem cubic_projector_pairs (E : Sym2) (h : E.a + E.d = 1) :",
        "theorem cubic_projector_pairs (E : Sym2) :",
        "cubic_projector_pairs", "refute"),
    "M22_cubic_value_additive": (
        "cubicVal (smul half E00 + smul half Pp) = Q.mk ⟨9, 16, by decide⟩ ∧",
        "cubicVal (smul half E00 + smul half Pp) = Q.mk ⟨3, 4, by decide⟩ ∧",
        "cubic_not_effect_additive", "decide"),
    "M23_trace_form_offdiagonal_without_half": (
        "    (hE : Effect E) : v E = pair (repr v) E := by",
        "    (hE : Effect E) : v E = pair ⟨v E00, v Pp - v Pm, v E11⟩ E := by",
        "effect_additive_trace_form", "refute"),
    "M24_trace_form_reads_non_effect": (
        "    (hE : Effect E) : v E = pair (repr v) E := by",
        "    (hE : Effect E) : v E = pair ⟨v E00, (v ⟨1, 1, 1⟩ - v E00 - v E11) * half, v E11⟩ E := by",
        "effect_additive_trace_form", "refute"),
    "M25_trace_drops_additivity": (
        "theorem repr_trace (v : Sym2 → Rat) (hv : Additive v) (hu : v one = 1) :",
        "theorem repr_trace (v : Sym2 → Rat) (hu : v one = 1) :",
        "repr_trace", "refute"),
    "M26_psd_drops_additivity": (
        "theorem repr_psd (v : Sym2 → Rat) (hv : Additive v) (hpos : ∀ E, Effect E → 0 ≤ v E) :",
        "theorem repr_psd (v : Sym2 → Rat) (hpos : ∀ E, Effect E → 0 ≤ v E) :",
        "repr_psd", "refute"),
    "M27_frame_sum_drops_positive_exponent": (
        "theorem frame_sum_iff (p : Nat) (hp : 1 ≤ p) :",
        "theorem frame_sum_iff (p : Nat) :",
        "frame_sum_iff", "refute"),
    "M28_unit_triple_drops_positive_exponent": (
        "theorem powR_unit_triple_zero_iff (p : Nat) (hp : 1 ≤ p) :",
        "theorem powR_unit_triple_zero_iff (p : Nat) :",
        "powR_unit_triple_zero_iff", "refute"),
    "M29_hermitian_additivity_real_directions_only": (
        "    (hA : ∀ a0 b0 a1 b1, hermReadout h00 h11 p q a0 b0 a1 b1 =\n"
        "      hermReadout h00 h11 p q a0 b0 0 0 + hermReadout h00 h11 p q 0 0 a1 b1) :",
        "    (hA : ∀ a0 a1, hermReadout h00 h11 p q a0 0 a1 0 =\n"
        "      hermReadout h00 h11 p q a0 0 0 0 + hermReadout h00 h11 p q 0 0 a1 0) :",
        "herm_sector_additive_offdiag", "refute"),
    "M30_iterate_witness_drops_membership": (
        "(S : List (Perm n)) (σ : Perm n) (hσ : σ ∈ S)",
        "(S : List (Perm n)) (σ : Perm n)",
        "transitive_of_iterEdge", "refute"),
    "M31_galois_fixes_N1": (
        "N0 (sigma x) = N0 x ∧ N1 (sigma x) = -N1 x := by",
        "N0 (sigma x) = N0 x ∧ N1 (sigma x) = N1 x := by",
        "sigma_norms", "refute"),
    "M32_sorkin_selects_quadratic_coefficient": (
        "a b c = 0) ↔ be = 0 := by",
        "a b c = 0) ↔ al = 0 := by",
        "sorkin_selects_quadratic", "refute"),
    "M33_first_power_fit_determinant_zero": (
        "det2 14 1 0 = -1 := by",
        "det2 14 1 0 = 0 := by",
        "first_power_fit", "decide"),
}

REFUTATIONS = {
    "M1_fermat_exponent_three": """
example (H : ∀ p : Nat, 3 ^ p + 4 ^ p = 5 ^ p ↔ p = 3) : False :=
  absurd ((H 2).1 (by decide)) (by decide)
""",
    "M2_context_free_drops_positive_exponent": """
example (H : ∀ p : Nat, (powerNums p stdContext psi110).head! * powerDen p rotContext psi110 =
    (powerNums p rotContext psi110).head! * powerDen p stdContext psi110 ↔ p = 2) : False :=
  absurd ((H 0).1 (by decide)) (by decide)
""",
    "M5_sorkin_quartic_coefficient_six": """
example (H : ∀ al be a b c : Int,
    sorkinI3 (fun t => al * (t * t) + be * (t * t * t * t)) a b c =
      6 * (be * (a * (b * (c * (a + b + c)))))) : False :=
  absurd (H 0 1 1 1 1) (by decide)
""",
    "M6_unit_triple_selects_square": """
example (H : ∀ p : Nat, 1 ≤ p → (sorkinI3 (powR p) 1 1 1 = 0 ↔ p = 2)) : False :=
  absurd ((H 1 (by decide)).1 (by decide)) (by decide)
""",
    "M7_two_triples_drop_positive_exponent": """
example (H : ∀ p : Nat,
    (sorkinI3 (powR p) 1 1 1 = 0 ∧ sorkinI3 (powR p) 1 1 (-1) = 0) ↔ p = 2) : False :=
  absurd ((H 0).1 (by decide)) (by decide)
""",
    "M8_first_power_drops_nonzero_scale": """
example (H : ∀ r00 r01 r11 k : Int,
    ¬ (form2 r00 r01 r11 5 0 = 25 * k ∧ form2 r00 r01 r11 0 5 = 0 ∧
        7 * form2 r00 r01 r11 3 4 = 25 * 3 * k ∧ 7 * form2 r00 r01 r11 4 3 = 25 * 4 * k)) :
    False :=
  H 0 0 0 0 (by decide)
""",
    "M12_galois_selects_wrong_coefficient": """
example (H : ∀ A B : Int, (∀ x, Z12.readout A B (Z12.sigma x) = Z12.readout A B x) ↔ A = 0) :
    False := by
  have h := (H 1 0).1 (fun x => by
    simp only [Z12.readout, Int.zero_mul, Int.add_zero, (Z12.sigma_norms x).1])
  exact absurd h (by decide)
""",
    "M13_sector_drops_transitivity": """
example (H : ∀ (n : Nat) (G : Nat → Nat → Int) (S : List (Sector.Perm n)),
    (∀ i j, i < n → j < n → G i j = G j i) → Sector.SectorAdditive n G →
    (∀ σ ∈ S, Sector.Invariant n G σ) →
    ∀ i j, i < n → j < n → G i j = if i = j then G 0 0 else 0) : False := by
  have h := H 2 Sector.diag12 [] (fun i j _ _ => Sector.diag12_countermodel.2.1 i j)
    Sector.diag12_countermodel.1 (fun σ hσ => by cases hσ) 1 1 (by decide) (by decide)
  rw [if_pos rfl] at h
  exact Sector.diag12_countermodel.2.2.1 h
""",
    "M14_sector_drops_additivity": """
example (H : ∀ (n : Nat) (G : Nat → Nat → Int) (S : List (Sector.Perm n)),
    (∀ i j, i < n → j < n → G i j = G j i) →
    (∀ σ ∈ S, Sector.Invariant n G σ) → Sector.Transitive n S →
    ∀ i j, i < n → j < n → G i j = if i = j then G 0 0 else 0) : False := by
  have h := H 2 Sector.unif12 [Sector.swap01 2 (by decide)]
    (fun i j _ _ => Sector.unif12_countermodel.2.2.1 i j)
    (fun σ hσ => by rw [List.mem_singleton.mp hσ]; exact Sector.unif12_countermodel.1)
    Sector.unif12_countermodel.2.1 0 1 (by decide) (by decide)
  exact absurd h (by decide)
""",
    "M15_sector_drops_symmetry": """
example (H : ∀ (n : Nat) (G : Nat → Nat → Int) (S : List (Sector.Perm n)),
    Sector.SectorAdditive n G →
    (∀ σ ∈ S, Sector.Invariant n G σ) → Sector.Transitive n S →
    ∀ i j, i < n → j < n → G i j = if i = j then G 0 0 else 0) : False := by
  have h := H 2 Sector.skew12 [Sector.swap01 2 (by decide)] Sector.skew12_countermodel.1
    (fun σ hσ => by rw [List.mem_singleton.mp hσ]; exact Sector.skew12_countermodel.2.1)
    Sector.unif12_countermodel.2.1 0 1 (by decide) (by decide)
  exact absurd h (by decide)
""",
    "M16_sector_drops_invariance": """
example (H : ∀ (n : Nat) (G : Nat → Nat → Int) (S : List (Sector.Perm n)),
    (∀ i j, i < n → j < n → G i j = G j i) → Sector.SectorAdditive n G →
    Sector.Transitive n S →
    ∀ i j, i < n → j < n → G i j = if i = j then G 0 0 else 0) : False := by
  have h := H 2 Sector.diag12 [Sector.swap01 2 (by decide)]
    (fun i j _ _ => Sector.diag12_countermodel.2.1 i j) Sector.diag12_countermodel.1
    Sector.unif12_countermodel.2.1 1 1 (by decide) (by decide)
  rw [if_pos rfl] at h
  exact Sector.diag12_countermodel.2.2.1 h
""",
    "M17_trace_form_drops_additivity": """
example (H : ∀ (v : Effect2.Sym2 → Rat) (E : Effect2.Sym2), Effect2.Effect E →
    v E = Effect2.pair (Effect2.repr v) E) : False :=
  absurd (H Effect2.squareVal (Effect2.smul Effect2.half Effect2.one) (by decide)) (by decide)
""",
    "M18_trace_form_drops_effect": """
example (H : ∀ (v : Effect2.Sym2 → Rat), Effect2.Additive v → ∀ E : Effect2.Sym2,
    v E = Effect2.pair (Effect2.repr v) E) : False := by
  let w : Effect2.Sym2 → Rat := fun E => if Effect2.Effect E then E.a + E.d else 0
  have hw : Effect2.Additive w := by
    intro E F hE hF hEF
    simp only [w, if_pos hE, if_pos hF, if_pos hEF, Effect2.add_a, Effect2.add_d]
    rat_ring
  exact absurd (H w hw (Effect2.one + Effect2.one)) (by decide)
""",
    "M19_trace_drops_unit": """
example (H : ∀ (v : Effect2.Sym2 → Rat), Effect2.Additive v →
    (Effect2.repr v).a + (Effect2.repr v).d = 1) : False := by
  have h := H Effect2.doubleVal Effect2.doubleVal_control.1
  rw [Effect2.doubleVal_control.2.2] at h
  exact absurd h (by decide)
""",
    "M20_psd_drops_nonnegativity": """
example (H : ∀ (v : Effect2.Sym2 → Rat), Effect2.Additive v → Effect2.PSD (Effect2.repr v)) :
    False :=
  Effect2.tiltVal_control.2.2.2 (H Effect2.tiltVal Effect2.tiltVal_control.1)
""",
    "M21_cubic_projector_pairs_drop_trace_one": """
example (H : ∀ E : Effect2.Sym2, Effect2.cubicVal E + Effect2.cubicVal (Effect2.compl E) = 1) :
    False :=
  absurd (H (Effect2.E00 + Effect2.E00)) (by decide)
""",
    "M23_trace_form_offdiagonal_without_half": """
example (H : ∀ (v : Effect2.Sym2 → Rat), Effect2.Additive v → ∀ E, Effect2.Effect E →
    v E = Effect2.pair ⟨v Effect2.E00, v Effect2.Pp - v Effect2.Pm, v Effect2.E11⟩ E) : False :=
  absurd (H (Effect2.pair Effect2.Pp) (Effect2.pair_additive _) Effect2.Pp
    Effect2.basis_effects.2.2.1) (by decide)
""",
    "M24_trace_form_reads_non_effect": """
example (H : ∀ (v : Effect2.Sym2 → Rat), Effect2.Additive v → ∀ E, Effect2.Effect E →
    v E = Effect2.pair ⟨v Effect2.E00, (v ⟨1, 1, 1⟩ - v Effect2.E00 - v Effect2.E11) * Effect2.half,
      v Effect2.E11⟩ E) : False := by
  let w : Effect2.Sym2 → Rat := fun E => if Effect2.Effect E then Effect2.pair Effect2.Pp E else 0
  have hw : Effect2.Additive w := by
    intro E F hE hF hEF
    simp only [w, if_pos hE, if_pos hF, if_pos hEF]
    exact Effect2.pair_additive _ E F hE hF hEF
  exact absurd (H w hw Effect2.Pp Effect2.basis_effects.2.2.1) (by decide)
""",
    "M25_trace_drops_additivity": """
example (H : ∀ v : Effect2.Sym2 → Rat, v Effect2.one = 1 →
    (Effect2.repr v).a + (Effect2.repr v).d = 1) : False := by
  have h := H (fun E => if E = Effect2.one then 1 else 0) (by decide)
  revert h; decide
""",
    "M26_psd_drops_additivity": """
example (H : ∀ v : Effect2.Sym2 → Rat, (∀ E, Effect2.Effect E → 0 ≤ v E) →
    Effect2.PSD (Effect2.repr v)) : False := by
  have h := H (fun E => if E = Effect2.Pp then 1 else 0)
    (fun E _ => by by_cases h : E = Effect2.Pp <;> simp [h] <;> decide)
  revert h; decide
""",
    "M27_frame_sum_drops_positive_exponent": """
example (H : ∀ p : Nat, powerDen p stdContext e1 = 5 ^ p ∧
    (powerDen p frameContext e1 = 5 ^ p ↔ p = 2)) : False :=
  absurd (H 0).1 (by decide)
""",
    "M28_unit_triple_drops_positive_exponent": """
example (H : ∀ p : Nat, sorkinI3 (powR p) 1 1 1 = 0 ↔ p = 1 ∨ p = 2) : False := by
  have := (H 0).1; revert this; decide
""",
    "M29_hermitian_additivity_real_directions_only": """
example (H : ∀ h00 h11 p q : Int, (∀ a0 a1, Sector.hermReadout h00 h11 p q a0 0 a1 0 =
      Sector.hermReadout h00 h11 p q a0 0 0 0 + Sector.hermReadout h00 h11 p q 0 0 a1 0) →
    p = 0 ∧ q = 0) : False :=
  absurd (H 1 1 0 1 Sector.imag_leak_countermodel.1).2 (by decide)
""",
    "M30_iterate_witness_drops_membership": """
example (H : ∀ {n : Nat} (S : List (Sector.Perm n)) (σ : Sector.Perm n),
    (∀ e, e < n → ∃ k, OmegaCodex.LocalGlobalObstruction.iterEdge σ.fwd k 0 = e) →
    Sector.Transitive n S) : False := by
  have h := H ([] : List (Sector.Perm 2)) (Sector.swap01 2 (by decide))
    (fun e he => match e, he with
      | 0, _ => ⟨0, rfl⟩
      | 1, _ => ⟨1, rfl⟩) 1 (by decide)
  have key : ∀ j, Sector.Reach ([] : List (Sector.Perm 2)) 0 j → j = 0 := by
    intro j hr
    induction hr with
    | refl => rfl
    | fwd hm _ _ => cases hm
    | bwd hm _ _ => cases hm
  exact absurd (key 1 h) (by decide)
""",
    "M31_galois_fixes_N1": """
example (H : ∀ x : Z12, Z12.N0 (Z12.sigma x) = Z12.N0 x ∧ Z12.N1 (Z12.sigma x) = Z12.N1 x) :
    False :=
  absurd (H Z12.vplus).2 (by decide)
""",
    "M32_sorkin_selects_quadratic_coefficient": """
example (H : ∀ al be : Int,
    (∀ a b c, sorkinI3 (fun t => al * (t * t) + be * (t * t * t * t)) a b c = 0) ↔ al = 0) :
    False :=
  absurd ((H 1 0).1 (fun a b c => by rw [sorkin_quadratic_quartic]; simp)) (by decide)
""",
}

DECL_START = re.compile(r"^(?:private )?(?:theorem|def|abbrev|example|instance|structure|inductive)\s+(\S*)")
ERROR_LINE = re.compile(r":(\d+):\d+: error")
CUT_AT = re.compile(r"^(?:/--|/-!|(?:private )?(?:theorem|def|abbrev|instance|structure|inductive|example)\s|@\[|open \S+ in$|namespace |end )")
NS_OPEN = re.compile(r"^namespace (\S+)")
NS_END = re.compile(r"^end (\S+)")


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


SECTION = re.compile(r"^/-! ## \d", re.M)


def own_section(text, new):
    """The preamble (imports, docstring, namespace, opens) and the numbered section that holds
    the mutated text; the numbered sections share no declarations, so the others are left out."""
    pos = text.index(new)
    starts = [m.start() for m in SECTION.finditer(text)]
    begin = max(s for s in starts if s <= pos)
    return text[:starts[0]] + text[begin:]


def cut_after(text, new):
    """The copy up to the first declaration start after the mutated text (the mutated
    declaration is then the last one), with the namespaces still open there closed."""
    start = text.index(new) + len(new)
    lines = text.splitlines(keepends=True)
    pos, cut = 0, len(lines)
    for i, line in enumerate(lines):
        if pos >= start and CUT_AT.match(line):
            cut = i
            break
        pos += len(line)
    head = lines[:cut]
    stack = []
    for line in head:
        m = NS_OPEN.match(line)
        if m:
            stack.append(m.group(1))
            continue
        m = NS_END.match(line)
        if m and stack and stack[-1] == m.group(1):
            stack.pop()
    return "".join(head) + "".join(f"\nend {ns}\n" for ns in reversed(stack))


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class BornPowerTraceFormMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_at_least_six_mutations(self):
        self.assertGreaterEqual(len(MUTATIONS), 6)

    def test_every_refute_mutation_has_a_refutation(self):
        for label, (_old, _new, _decl, kind) in MUTATIONS.items():
            self.assertIn(kind, ("decide", "refute"), label)
            self.assertEqual(kind == "refute", label in REFUTATIONS, label)

    def test_original_with_refutations_compiles(self):
        marker = "end " + OUTER
        self.assertEqual(self.original.count(marker), 1)
        block = "\n".join(REFUTATIONS.values())
        result = self._compile(self.original.replace(marker, block + "\n" + marker, 1))
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, output)
        self.assertNotIn("sorry", output)
        self.assertEqual(output.count("error"), 0, output)

    def test_mutations_fail_at_the_mutated_statement(self):
        texts = {}
        for label, (old, new, _decl, _kind) in MUTATIONS.items():
            self.assertEqual(self.original.count(old), 1, label)
            mutated = self.original.replace(old, new, 1)
            texts[label] = cut_after(own_section(mutated, new), new)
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
            path = tmp / "BornPowerTraceFormMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
