"""Statement mutations of ShadowPhaseBlindDescent that must fail to compile.

Each mutation changes a fixture value, a theorem statement or a hypothesis so that the
statement becomes false. A mutation that still compiles means the theorem did not carry the
content it claims. Gated like the other real-Lean mutation tests.

The module imports ClassicalCorner; each copy is compiled with `lake env lean`, so the
module itself need not be a build root.

Every mutation names the declaration where the first compile error must land, and how its
falsity is shown:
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
SOURCE = ROOT / "lean4/WitnessedDifference/ShadowPhaseBlindDescent.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_rotation_defect_entry_wrong": (
        "if j = i then 337 else 288) := by",
        "if j = i then 336 else 288) := by",
        "rotation_population_composition_fails", "decide"),
    "M2_hadamard_kernel_idempotent_scale": (
        "= 2 * popK hadamard j i) ∧",
        "= 3 * popK hadamard j i) ∧",
        "hadamard_population_composition_fails", "decide"),
    "M3_common_phase_dephases": (
        "lsum mu4.elems (fun t => phasedNorm (fun _ => t) c) = 196 ∧",
        "lsum mu4.elems (fun t => phasedNorm (fun _ => t) c) = 100 ∧",
        "correlated_phase_keeps_cross_terms", "decide"),
    "M4_postselection_keeps_marginal": (
        "fsum 2 (fun y => mmul (measureK 0) p y 1)) = (2, 1) := by",
        "fsum 2 (fun y => mmul (measureK 0) p y 1)) = (1, 1) := by",
        "postselection_changes_marginal", "decide"),
    "M5_adaptive_reset_is_swap": (
        "(∀ z x, forgetAdaptive resetK idThenSwap z x = idm2 z x) ∧",
        "(∀ z x, forgetAdaptive resetK idThenSwap z x = swap2 z x) ∧",
        "adaptive_not_of_product_form", "decide"),
    "M6_averaging_kernel_no_strictness": (
        "fsum 2 (fun i => iabs (mv onesMat (fun j => if j.val = 0 then 1 else -1) i)) <\n      2 *",
        "fsum 2 (fun i => iabs (mv onesMat (fun j => if j.val = 0 then 1 else -1) i)) <\n      0 *",
        "averaging_kernel_strict", "decide"),
    "M7_projective_descent_without_zero_point": (
        "    DescendsRay M ↔ RowSparse M :=",
        "    DescendsCross M ↔ RowSparse M :=",
        "descendsRay_iff_rowSparse", "refute"),
    "M8_l1_contraction_drops_positivity": (
        "    (hT : ∀ i j, 0 ≤ T i j) (hcol : ∀ j, fsum m (fun i => T i j) = d) (x : Fin n → Int) :",
        "    (hcol : ∀ j, fsum m (fun i => T i j) = d) (x : Fin n → Int) :",
        "stochastic_l1_contraction", "refute"),
    "M9_l1_locus_sum_not_product": (
        "      ∀ i, 0 ≤ x i * y i := by",
        "      ∀ i, 0 ≤ x i + y i := by",
        "l1_additive_iff", "refute"),
    "M10_rays_drop_nonzero_total": (
        "(hsx : fsum n x ≠ 0) (hsy : fsum n y ≠ 0) :",
        "(hsy : fsum n y ≠ 0) :",
        "normalisation_fibres_are_rays", "refute"),
    "M11_equal_totals_drop_nonzero": (
        "(ht : fsum n x = fsum n y) (h0 : fsum n x ≠ 0) (j : Fin n) : x j = y j := by",
        "(ht : fsum n x = fsum n y) (j : Fin n) : x j = y j := by",
        "same_normalisation_same_total", "refute"),
    "M12_population_composition_drops_sparsity": (
        "    (hA : ColSparse A) (j : Fin m) (i : Fin n) :",
        "    (j : Fin m) (i : Fin n) :",
        "popK_mul_of_colSparse", "refute"),
    "M13_phase_readout_extra_factor": (
        "      (G.elems.length : Int) ^ n * fsum n (fun j => GaussInt.norm (a j)) := by",
        "      (G.elems.length : Int) ^ (n + 1) * fsum n (fun j => GaussInt.norm (a j)) := by",
        "phase_average_readout", "refute"),
    "M14_weak_decoherence_drops_condition": (
        "    (hw : ∀ j k, j ≠ k → (D j k).re = 0) (c : Fin m → Int) :",
        "    (c : Fin m → Int) :",
        "weak_decoherence_additive", "refute"),
    "M15_rademacher_extra_factor": (
        "      2 ^ n * fsum n (fun j => A j * A j) := by",
        "      2 ^ (n + 1) * fsum n (fun j => A j * A j) := by",
        "rademacher_sign_average", "refute"),
    "M16_mixture_drops_column_sums": (
        "    (hcol : ∀ j, fsum m (fun i => T i j) = d) (i0 : Fin m) (j0 : Fin n) :",
        "    (i0 : Fin m) (j0 : Fin n) :",
        "mixture_of_functions_general", "refute"),
    "M17_residual_drops_hermitian": (
        "    (hD : ∀ j k, D k j = GaussInt.conj (D j k)) (c : Fin m → Int) :",
        "    (c : Fin m → Int) :",
        "coarse_grain_residual", "refute"),
    "M18_tensor_instability_drops_nonzero": (
        "(b b' : Int) (hb : b ≠ 0) (hb' : b' ≠ 0) :",
        "(b b' : Int) (hb' : b' ≠ 0) :",
        "weak_decoherence_not_tensor_stable", "refute"),
    "M19_squares_always_descend": (
        "    DescendsSq M ↔ RowSparse M :=",
        "    DescendsSq M :=",
        "descendsSq_iff_rowSparse", "refute"),
    "M20_gaussian_always_descends": (
        "    DescendsG M ↔ RowSparseG M :=",
        "    DescendsG M :=",
        "descendsG_iff_rowSparseG", "refute"),
    "M21_always_lumpable_descent": (
        "    (∃ T, DescendsTo M r T) ↔ Lumpable M r := by",
        "    (∃ T, DescendsTo M r T) := by",
        "descends_iff_lumpable", "refute"),
    "M22_dephasing_keeps_off_diagonal": (
        "      (if j = k then (G.elems.length : Int) ^ n * (rho j k).re else 0) ∧",
        "      (G.elems.length : Int) ^ n * (rho j k).re ∧",
        "phase_average_dephases", "refute"),
    "M23_forget_law_doubled": (
        "    forgetCompose K L z x = mmul (forget L) (forget K) z x := by",
        "    forgetCompose K L z x = 2 * mmul (forget L) (forget K) z x := by",
        "forget_law", "refute"),
    "M24_signed_bound_one_negative_mass": (
        "    iabs (fsum N (fun i => w i * f i)) ≤ B * (fsum N w + (negMass w + negMass w)) := by",
        "    iabs (fsum N (fun i => w i * f i)) ≤ B * (fsum N w + negMass w) := by",
        "signed_expectation_bound", "refute"),
    "M25_signed_bound_drops_sup_bound": (
        "theorem signed_expectation_bound {N : Nat} (w f : Fin N → Int) (B : Int)\n    (hf : ∀ i, iabs (f i) ≤ B) :",
        "theorem signed_expectation_bound {N : Nat} (w f : Fin N → Int) (B : Int) :",
        "signed_expectation_bound", "refute"),
    "M26_unit_factor_drops_zero_clause": (
        "      ((phi.re = 0 ∧ phi.im = 0) → (psi.re = 0 ∧ psi.im = 0)) ∧\n",
        "",
        "same_norm_iff_unit_factor", "refute"),
    "M27_weights_total_drops_column_sums": (
        "    (hcol : ∀ j, fsum m (fun i => T i j) = d) :\n    fnSum (finList m) n (fun f => funWeight T f) = d ^ n := by",
        "    :\n    fnSum (finList m) n (fun f => funWeight T f) = d ^ n := by",
        "funWeight_total", "refute"),
    "M28_local_instrument_drops_mass": (
        "    (d : Int) (hK : ∀ x, fsum A (fun a => fsum Y (fun y => K a y x)) = d)\n",
        "    (d : Int)\n",
        "local_instrument_keeps_marginal", "refute"),
    "M29_l1_contraction_drops_column_sums": (
        "(hT : ∀ i j, 0 ≤ T i j) (hcol : ∀ j, fsum m (fun i => T i j) = d) (x",
        "(hT : ∀ i j, 0 ≤ T i j) (x",
        "stochastic_l1_contraction", "refute"),
    "M30_rays_drop_nonnegativity": (
        "(x y : Fin n → Int) (hx : ∀ j, 0 ≤ x j)\n    (hy : ∀ j, 0 ≤ y j) (hsx",
        "(x y : Fin n → Int)\n    (hsx",
        "normalisation_fibres_are_rays", "refute"),
    "M31_forgetting_drops_positivity": (
        "    (hpos : ∀ o x k, 0 ≤ blockRow (M o) r x k)\n",
        "",
        "quotient_forgetting_markov", "refute"),
    "M32_forgetting_drops_lumpability": (
        "(d : Int) (hl : ∀ o, Lumpable (M o) r)\n    (hpos",
        "(d : Int)\n    (hpos",
        "quotient_forgetting_markov", "refute"),
    "M33_markov_descent_drops_positivity": (
        "      Lumpable M r ∧ ∀ x k, 0 ≤ blockRow M r x k := by",
        "      Lumpable M r := by",
        "descends_markov_iff", "refute"),
    "M34_column_shear_stochastic": (
        "    transposeM shear 1 0 < 0 ∧",
        "    0 ≤ transposeM shear 1 0 ∧",
        "column_shear_mass_not_stochastic", "decide"),
    "M35_fair_report_no_negative_mass": (
        "negMass w = 1 := by",
        "negMass w = 0 := by",
        "signed_hidden_fair_report", "decide"),
    "M36_adaptive_fixture_transposed": (
        "(∀ z x, forgetAdaptive measureK idThenSwap z x = if z.val = 0 then 1 else 0) ∧",
        "(∀ z x, forgetAdaptive measureK idThenSwap z x = if x.val = 0 then 1 else 0) ∧",
        "adaptive_differs_from_each_continuation", "decide"),
    "M37_population_action_without_squares": (
        "    mmul (mmul A (diagM p)) (transposeM A) j j = mv (popK A) p j := by",
        "    mmul (mmul A (diagM p)) (transposeM A) j j = mv A p j := by",
        "population_action", "refute"),
    "M38_inner_product_drops_test_weight": (
        "      (G.elems.length : Int) ^ n * fsum n (fun j => GaussInt.norm (u j) * GaussInt.norm (c j)) := by",
        "      (G.elems.length : Int) ^ n * fsum n (fun j => GaussInt.norm (c j)) := by",
        "phase_average_inner_product", "refute"),
    "M39_hadamard_square_entry_wrong": (
        "mv hadamard (fun _ => 1) i = if i.val = 0 then 4 else 0) ∧",
        "mv hadamard (fun _ => 1) i = if i.val = 0 then 2 else 0) ∧",
        "hadamard_not_descends", "decide"),
    "M40_ones_map_not_cross_descent": (
        "    DescendsCross onesMat ∧ ¬ RowSparse onesMat ∧ ¬ DescendsRay onesMat := by",
        "    ¬ DescendsCross onesMat ∧ ¬ RowSparse onesMat ∧ ¬ DescendsRay onesMat := by",
        "onesMat_descendsCross_not_rowSparse", "refute"),
    "M41_i_twist_not_separating": (
        "    GaussInt.norm (mvG M (pairVecG 0 1 ⟨1, 0⟩ ⟨0, 1⟩) 0) ≠",
        "    GaussInt.norm (mvG M (pairVecG 0 1 ⟨1, 0⟩ ⟨0, 1⟩) 0) =",
        "i_twist_needed", "decide"),
    "M42_bad_lump_lumpable": (
        "theorem badLump_not_lumpable : ¬ Lumpable badLump badReports := by",
        "theorem badLump_not_lumpable : Lumpable badLump badReports := by",
        "badLump_not_lumpable", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M7_projective_descent_without_zero_point": """
example (H : ∀ {m n : Nat} (M : Fin m → Fin n → Int), DescendsCross M ↔ RowSparse M) :
    False :=
  onesMat_descendsCross_not_rowSparse.2.1 ((H onesMat).1 onesMat_descendsCross_not_rowSparse.1)
""",
    "M8_l1_contraction_drops_positivity": """
example (H : ∀ {m n : Nat} (T : Fin m → Fin n → Int) (d : Int)
    (hcol : ∀ j, fsum m (fun i => T i j) = d) (x : Fin n → Int),
    fsum m (fun i => iabs (mv T x i)) ≤ d * fsum n (fun j => iabs (x j))) : False :=
  absurd (H (m := 1) (n := 1) (fun _ _ => -1) (-1) (by decide) (fun _ => 1)) (by decide)
""",
    "M9_l1_locus_sum_not_product": """
example (H : ∀ (n : Nat) (x y : Fin n → Int),
    fsum n (fun i => iabs (x i + y i)) = fsum n (fun i => iabs (x i)) + fsum n (fun i => iabs (y i)) ↔
      ∀ i, 0 ≤ x i + y i) : False :=
  absurd ((H 1 (fun _ => -1) (fun _ => -1)).1 (by decide) 0) (by decide)
""",
    "M10_rays_drop_nonzero_total": """
example (H : ∀ {n : Nat} (x y : Fin n → Int) (hx : ∀ j, 0 ≤ x j)
    (hy : ∀ j, 0 ≤ y j) (hsy : fsum n y ≠ 0),
    CrossEq x y ↔ ∃ a b : Int, 0 < a ∧ 0 < b ∧ ∀ j, a * x j = b * y j) : False := by
  obtain ⟨a, b, _, hb, h⟩ := (H (n := 1) (fun _ => 0) (fun _ => 1) (by decide) (by decide)
    (by decide)).1 (by unfold CrossEq; decide)
  have e := h 0
  simp only [Int.mul_zero, Int.mul_one] at e
  omega
""",
    "M11_equal_totals_drop_nonzero": """
example (H : ∀ {n : Nat} (x y : Fin n → Int) (h : CrossEq x y)
    (ht : fsum n x = fsum n y) (j : Fin n), x j = y j) : False :=
  absurd (H (n := 2) (fun j => if j.val = 0 then 1 else -1) (fun j => if j.val = 0 then 2 else -2)
    (by unfold CrossEq; decide) (by decide) 0) (by decide)
""",
    "M12_population_composition_drops_sparsity": """
example (H : ∀ {m k n : Nat} (B : Fin m → Fin k → Int) (A : Fin k → Fin n → Int)
    (j : Fin m) (i : Fin n), popK (mmul B A) j i = mmul (popK B) (popK A) j i) : False :=
  hadamard_population_composition_fails.2.2.1 (H hadamard hadamard 0 1)
""",
    "M13_phase_readout_extra_factor": """
example (H : ∀ (G : PhaseList) (n : Nat) (a : Fin n → GaussInt),
    fnSum G.elems n (fun g => phasedNorm g a) =
      (G.elems.length : Int) ^ (n + 1) * fsum n (fun j => GaussInt.norm (a j))) : False :=
  absurd (H mu2 1 (fun _ => ⟨1, 0⟩)) (by decide)
""",
    "M14_weak_decoherence_drops_condition": """
example (H : ∀ (m : Nat) (D : Fin m → Fin m → GaussInt) (c : Fin m → Int),
    fsum m (fun j => fsum m (fun k => c j * c k * (D j k).re)) =
      fsum m (fun j => c j * c j * (D j j).re)) : False :=
  absurd (H 2 (fun _ _ => ⟨1, 0⟩) (fun _ => 1)) (by decide)
""",
    "M15_rademacher_extra_factor": """
example (H : ∀ (n : Nat) (A : Fin n → Int),
    fnSum signs n (fun s => fsum n (fun j => s j * A j) * fsum n (fun j => s j * A j)) =
      2 ^ (n + 1) * fsum n (fun j => A j * A j)) : False :=
  absurd (H 1 (fun _ => 1)) (by decide)
""",
    "M16_mixture_drops_column_sums": """
example (H : ∀ {m n : Nat} (T : Fin m → Fin n → Int) (d : Int) (i0 : Fin m) (j0 : Fin n),
    fnSum (finList m) n (fun f => funWeight T f * (if f j0 = i0 then 1 else 0)) * d =
      T i0 j0 * d ^ n) : False :=
  absurd (H (m := 1) (n := 2) (fun _ _ => 1) 2 0 0) (by decide)
""",
    "M17_residual_drops_hermitian": """
example (H : ∀ (m : Nat) (D : Fin m → Fin m → GaussInt) (c : Fin m → Int),
    fsum m (fun j => fsum m (fun k => c j * c k * (D j k).re)) -
        fsum m (fun j => c j * c j * (D j j).re) =
      upperSum m (fun j k => c j * c k * (D j k).re) +
        upperSum m (fun j k => c j * c k * (D j k).re) ∧
    fsum m (fun j => fsum m (fun k => c j * c k * (D j k).im)) = 0) : False :=
  absurd (H 2 (fun j k => if j = k then ⟨0, 0⟩ else ⟨0, 1⟩) (fun _ => 1)).2 (by decide)
""",
    "M18_tensor_instability_drops_nonzero": """
example (H : ∀ (b b' : Int) (hb' : b' ≠ 0),
    (GaussInt.mul ⟨0, b⟩ ⟨0, b'⟩).re = - (b * b') ∧
    (GaussInt.mul ⟨0, b⟩ ⟨0, b'⟩).re ≠ 0) : False :=
  (H 0 1 (by decide)).2 (by decide)
""",
    "M19_squares_always_descend": """
example (H : ∀ {m n : Nat} (M : Fin m → Fin n → Int), DescendsSq M) : False :=
  hadamard_not_descends.2.2.2 (H hadamard)
""",
    "M20_gaussian_always_descends": """
example (H : ∀ {m n : Nat} (M : Fin m → Fin n → GaussInt), DescendsG M) : False := by
  have := (descendsG_iff_rowSparseG (fun (_ : Fin 1) (_ : Fin 2) => (⟨1, 0⟩ : GaussInt))).1 (H _)
    0 0 1 (by decide) (by decide)
  exact absurd this (by decide)
""",
    "M21_always_lumpable_descent": """
example (H : ∀ {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R), ∃ T, DescendsTo M r T) :
    False :=
  badLump_not_lumpable ((descends_iff_lumpable badLump badReports).1 (H badLump badReports))
""",
    "M22_dephasing_keeps_off_diagonal": """
example (H : ∀ (G : PhaseList) (n : Nat) (rho : Fin n → Fin n → GaussInt) (j k : Fin n),
    fnSum G.elems n (fun g => (dconj g rho j k).re) = (G.elems.length : Int) ^ n * (rho j k).re ∧
    fnSum G.elems n (fun g => (dconj g rho j k).im) =
      (if j = k then (G.elems.length : Int) ^ n * (rho j k).im else 0)) : False :=
  absurd (H mu2 2 (fun _ _ => ⟨1, 0⟩) 0 1).1 (by decide)
""",
    "M23_forget_law_doubled": """
example (H : ∀ {A B X Y Z : Nat} (K : Fin A → Fin Y → Fin X → Int)
    (L : Fin B → Fin Z → Fin Y → Int) (z : Fin Z) (x : Fin X),
    forgetCompose K L z x = 2 * mmul (forget L) (forget K) z x) : False :=
  absurd (H (A := 1) (B := 1) (X := 1) (Y := 1) (Z := 1) (fun _ _ _ => 1) (fun _ _ _ => 1) 0 0)
    (by decide)
""",
    "M24_signed_bound_one_negative_mass": """
example (H : ∀ {N : Nat} (w f : Fin N → Int) (B : Int) (hf : ∀ i, iabs (f i) ≤ B),
    iabs (fsum N (fun i => w i * f i)) ≤ B * (fsum N w + negMass w)) : False :=
  absurd (H (N := 2) (fun i => if i.val = 0 then 1 else -1) (fun i => if i.val = 0 then 1 else -1) 1
    (by decide)) (by decide)
""",
    "M25_signed_bound_drops_sup_bound": """
example (H : ∀ {N : Nat} (w f : Fin N → Int) (B : Int),
    iabs (fsum N (fun i => w i * f i)) ≤ B * (fsum N w + (negMass w + negMass w))) : False :=
  absurd (H (N := 1) (fun _ => 1) (fun _ => 1) 0) (by decide)
""",
    "M26_unit_factor_drops_zero_clause": """
example (H : ∀ (psi phi : GaussInt), GaussInt.norm psi = GaussInt.norm phi ↔
      ∃ z : GaussInt, GaussInt.norm z = GaussInt.norm phi * GaussInt.norm phi ∧
        psi.re * GaussInt.norm phi = (GaussInt.mul z phi).re ∧
        psi.im * GaussInt.norm phi = (GaussInt.mul z phi).im) : False :=
  absurd ((H ⟨1, 0⟩ ⟨0, 0⟩).2 ⟨⟨0, 0⟩, by decide, by decide, by decide⟩) (by decide)
""",
    "M27_weights_total_drops_column_sums": """
example (H : ∀ {m n : Nat} (T : Fin m → Fin n → Int) (d : Int),
    fnSum (finList m) n (fun f => funWeight T f) = d ^ n) : False :=
  absurd (H (m := 1) (n := 1) (fun _ _ => 1) 0) (by decide)
""",
    "M28_local_instrument_drops_mass": """
example (H : ∀ {A Y X W : Nat} (K : Fin A → Fin Y → Fin X → Int) (d : Int)
    (p : Fin X → Fin W → Int) (w : Fin W),
    fsum A (fun a => fsum Y (fun y => mmul (K a) p y w)) = d * fsum X (fun x => p x w)) : False :=
  absurd (H (A := 1) (Y := 1) (X := 1) (W := 1) (fun _ _ _ => 1) 0 (fun _ _ => 1) 0) (by decide)
""",
    "M29_l1_contraction_drops_column_sums": """
example (H : ∀ {m n : Nat} (T : Fin m → Fin n → Int) (d : Int)
    (hT : ∀ i j, 0 ≤ T i j) (x : Fin n → Int),
    fsum m (fun i => iabs (mv T x i)) ≤ d * fsum n (fun j => iabs (x j))) : False :=
  absurd (H (m := 1) (n := 1) (fun _ _ => 1) 0 (by decide) (fun _ => 1)) (by decide)
""",
    "M30_rays_drop_nonnegativity": """
example (H : ∀ {n : Nat} (x y : Fin n → Int) (hsx : fsum n x ≠ 0) (hsy : fsum n y ≠ 0),
    CrossEq x y ↔ ∃ a b : Int, 0 < a ∧ 0 < b ∧ ∀ j, a * x j = b * y j) : False := by
  obtain ⟨a, b, ha, hb, h⟩ := (H (n := 1) (fun _ => 1) (fun _ => -1) (by decide) (by decide)).1
    (by unfold CrossEq; decide)
  have e := h 0
  simp only [Int.mul_one, Int.mul_neg] at e
  omega
""",
    "M31_forgetting_drops_positivity": """
example (H : ∀ {N R O : Nat} (M : Fin O → Fin N → Fin N → Int)
    (r : Fin N → Fin R) (d : Int) (hl : ∀ o, Lumpable (M o) r)
    (hmass : ∀ x, fsum O (fun o => fsum N (fun y => M o x y)) = d),
    (∀ o, DescendsTo (M o) r (lumpT (M o) r)) ∧
    (∀ l k, 0 ≤ fsum O (fun o => lumpT (M o) r l k)) ∧
    ∀ x, fsum R (fun k => fsum O (fun o => lumpT (M o) r (r x) k)) = d) : False :=
  absurd ((H (O := 1) (fun _ => shear) (fun x : Fin 2 => x) 1
    (fun _ => by unfold Lumpable; decide) (by decide)).2.1 0 1) (by decide)
""",
    "M32_forgetting_drops_lumpability": """
example (H : ∀ {N R O : Nat} (M : Fin O → Fin N → Fin N → Int)
    (r : Fin N → Fin R) (d : Int) (hpos : ∀ o x k, 0 ≤ blockRow (M o) r x k)
    (hmass : ∀ x, fsum O (fun o => fsum N (fun y => M o x y)) = d),
    (∀ o, DescendsTo (M o) r (lumpT (M o) r)) ∧
    (∀ l k, 0 ≤ fsum O (fun o => lumpT (M o) r l k)) ∧
    ∀ x, fsum R (fun k => fsum O (fun o => lumpT (M o) r (r x) k)) = d) : False :=
  badLump_not_lumpable ((descends_iff_lumpable badLump badReports).1
    ⟨_, (H (O := 1) (fun _ => badLump) badReports 1 (by decide) (by decide)).1 0⟩)
""",
    "M33_markov_descent_drops_positivity": """
example (H : ∀ {N R : Nat} (M : Fin N → Fin N → Int) (r : Fin N → Fin R),
    (∃ T, DescendsTo M r T ∧ ∀ l k, 0 ≤ T l k) ↔ Lumpable M r) : False := by
  obtain ⟨T, hT, hpos⟩ := (H shear (fun x : Fin 2 => x)).2 (by unfold Lumpable; decide)
  have e : blockRow shear (fun x : Fin 2 => x) 0 1 = T 0 1 :=
    blockRow_of_descends shear (fun x : Fin 2 => x) T hT 0 1
  have h3 : blockRow shear (fun x : Fin 2 => x) 0 1 = -1 := by decide
  have h2 := hpos 0 1
  omega
""",
    "M37_population_action_without_squares": """
example (H : ∀ {m n : Nat} (A : Fin m → Fin n → Int) (p : Fin n → Int) (j : Fin m),
    mmul (mmul A (diagM p)) (transposeM A) j j = mv A p j) : False :=
  absurd (H (m := 1) (n := 1) (fun _ _ => 2) (fun _ => 1) 0) (by decide)
""",
    "M38_inner_product_drops_test_weight": """
example (H : ∀ (G : PhaseList) (n : Nat) (u c : Fin n → GaussInt),
    fnSum G.elems n (fun g => phasedNorm g (fun j => GaussInt.mul (GaussInt.conj (u j)) (c j))) =
      (G.elems.length : Int) ^ n * fsum n (fun j => GaussInt.norm (c j))) : False :=
  absurd (H mu2 1 (fun _ => ⟨2, 0⟩) (fun _ => ⟨1, 0⟩)) (by decide)
""",
    "M40_ones_map_not_cross_descent": """
example (H : ¬ DescendsCross onesMat ∧ ¬ RowSparse onesMat ∧ ¬ DescendsRay onesMat) : False :=
  H.1 onesMat_descendsCross_not_rowSparse.1
""",
    "M42_bad_lump_lumpable": """
example (H : Lumpable badLump badReports) : False := badLump_not_lumpable H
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
class ShadowPhaseBlindDescentMutationTests(unittest.TestCase):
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
        marker = "end WitnessedDifference.ShadowPhaseBlindDescent"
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
            path = tmp / "ShadowPhaseBlindDescentMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
