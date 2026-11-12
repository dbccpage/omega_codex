"""Statement mutations of DropOneImports that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports ClassicalCorner and ComponentQuantum; each copy is compiled with
`lake env lean`, so the module itself need not be a build root.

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
SOURCE = ROOT / "lean4/WitnessedDifference/DropOneImports.lean"

MUTATIONS = {
    # label: (old, new, declaration of the first error, kind)
    "M1_identity_root_dropped": (
        "    bmul R R = idB ↔ (R = idB ∨ R = swapB) := by",
        "    bmul R R = idB ↔ R = idB := by",
        "bool_identity_square_roots", "decide"),
    "M2_identity_has_no_boolean_root": (
        "theorem bool_swap_no_square_root (R : M2 Bool) : bmul R R ≠ swapB := by",
        "theorem bool_swap_no_square_root (R : M2 Bool) : bmul R R ≠ idB := by",
        "bool_swap_no_square_root", "decide"),
    "M3_rational_root_drops_nonzero_scale": (
        "theorem rational_swap_no_square_root (M : M2 Int) (n : Int) (hn : n ≠ 0) :",
        "theorem rational_swap_no_square_root (M : M2 Int) (n : Int) :",
        "rational_swap_no_square_root", "refute"),
    "M4_half_step_entry_wrong": (
        "def halfStep2 : M2 GaussInt := ⟨⟨1, -1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, -1⟩⟩",
        "def halfStep2 : M2 GaussInt := ⟨⟨1, -1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩⟩",
        "gaussian_half_steps", "decide"),
    "M5_root_census_drops_nonzero_scale": (
        "theorem gaussian_swap_square_roots (W : M2 GaussInt) (n : Int) (hn : n ≠ 0)",
        "theorem gaussian_swap_square_roots (W : M2 GaussInt) (n : Int)",
        "gaussian_swap_square_roots", "refute"),
    "M6_root_census_three_roots": (
        "    M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep3 ∨ M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep4 := by",
        "    M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep3 := by",
        "gaussian_swap_square_roots", "refute"),
    "M7_f3_scale_two": (
        "theorem f3_gram : F3.adj * F3 = M2.smul ⟨3, 0⟩ idG := by decide",
        "theorem f3_gram : F3.adj * F3 = M2.smul ⟨2, 0⟩ idG := by decide",
        "f3_gram", "decide"),
    "M8_unitary_hypothesis_dropped": (
        "theorem f3_not_induced_by_unitary (W : M2 GaussInt) (n : Int) (hn : n ≠ 0)\n"
        "    (hU : W.adj * W = M2.smul ⟨n * n, 0⟩ idG) :",
        "theorem f3_not_induced_by_unitary (W : M2 GaussInt) (n : Int) (hn : n ≠ 0) :",
        "f3_not_induced_by_unitary", "refute"),
    "M9_antilinear_nonzero_dropped": (
        "theorem f3_not_induced_by_antilinear (W : M2 GaussInt) (hW : W ≠ zeroM) :",
        "theorem f3_not_induced_by_antilinear (W : M2 GaussInt) :",
        "f3_not_induced_by_antilinear", "refute"),
    "M10_calibration_drops_pair_test": (
        "    (h0 : ip (mulVecG F e0) (mulVecG F e1) = ⟨0, 0⟩)\n"
        "    (h1 : ip (mulVecG F (⟨1, 0⟩, ⟨1, 0⟩)) (mulVecG F (⟨1, 0⟩, ⟨-1, 0⟩)) = ⟨0, 0⟩) :",
        "    (h0 : ip (mulVecG F e0) (mulVecG F e1) = ⟨0, 0⟩) :",
        "orthogonal_calibration", "refute"),
    "M11_real_probe_allows_imaginary": (
        "theorem condConj_real_probe (p x : V2) (h1 : p.1.im = 0) (h2 : p.2.im = 0) :",
        "theorem condConj_real_probe (p x : V2) (h1 : p.1.im = 0) :",
        "condConj_real_probe", "refute"),
    "M12_orthogonality_strengthened_to_inner_product": (
        "    ip x y = ⟨0, 0⟩ ↔ ip (condConj x) (condConj y) = ⟨0, 0⟩ := by",
        "    ip x y = ip (condConj x) (condConj y) := by",
        "condConj_orthogonality", "refute"),
    "M13_countermodel_value_kept": (
        "    tpNum (condConj vecA) (condConj vecB) = 1 ∧",
        "    tpNum (condConj vecA) (condConj vecB) = 9 ∧",
        "condConj_countermodel_values", "decide"),
    "M14_ray_map_fixes_rays": (
        "    Par (condConj (s * x.1, s * x.2)) (condConj x) := by",
        "    Par (condConj (s * x.1, s * x.2)) x := by",
        "condConj_ray", "refute"),
    "M15_mass_shadow_drops_nonnegativity": (
        "theorem collapse_mass_shadow (w : Int × Int) (h1 : 0 ≤ w.1) (h2 : 0 ≤ w.2) :",
        "theorem collapse_mass_shadow (w : Int × Int) (h1 : 0 ≤ w.1) :",
        "collapse_mass_shadow", "refute"),
    "M16_census_drops_reversibility": (
        "theorem dilation_census (f g : Bool × Bool → Bool × Bool) (hl : ∀ x, g (f x) = x)\n"
        "    (hr : ∀ q, (f (q, false)).1 = collapse q) :",
        "theorem dilation_census (f g : Bool × Bool → Bool × Bool)\n"
        "    (hr : ∀ q, (f (q, false)).1 = collapse q) :",
        "dilation_census", "refute"),
    "M17_census_two_dilations": (
        "(hr : ∀ q, (f (q, false)).1 = collapse q) : ∃ p u : Bool, ∀ x, f x = dilation p u x := by",
        "(hr : ∀ q, (f (q, false)).1 = collapse q) : ∃ p : Bool, ∀ x, f x = dilation p p x := by",
        "dilation_census", "refute"),
    "M18_inner_derivation_sign": (
        "    D i j = innerS D * unitM i j - unitM i j * innerS D := by",
        "    D i j = unitM i j * innerS D - innerS D * unitM i j := by",
        "inner_derivation", "refute"),
    "M19_hamiltonian_drops_star": (
        "theorem hamiltonian_generator (D : Bool → Bool → M2 GaussInt) (hL : Leibniz D)\n"
        "    (hstar : ∀ i j, D j i = (D i j).adj) :",
        "theorem hamiltonian_generator (D : Bool → Bool → M2 GaussInt) (hL : Leibniz D) :",
        "hamiltonian_generator", "refute"),
    "M20_hamiltonian_unique_drops_hermitian": (
        "theorem hamiltonian_unique (H1 H2 : M2 GaussInt) (h1 : H1.adj = H1) (h2 : H2.adj = H2)",
        "theorem hamiltonian_unique (H1 H2 : M2 GaussInt) (h2 : H2.adj = H2)",
        "hamiltonian_unique", "refute"),
    "M21_split_dual_drops_nonzero_scale": (
        "theorem split_dual_no_root_of_minus_one (x : Int × Int) (n : Int) (hn : n ≠ 0) :",
        "theorem split_dual_no_root_of_minus_one (x : Int × Int) (n : Int) :",
        "split_dual_no_root_of_minus_one", "refute"),
    "M22_embedding_additive_for_products": (
        "theorem cx_mul (z w : GaussInt) : cx (z * w) = cx z * cx w := by",
        "theorem cx_mul (z w : GaussInt) : cx (z * w) = cx z + cx w := by",
        "cx_mul", "refute"),
    "M23_ring_endo_drops_unit": (
        "    (hmul : ∀ z w, φ (z * w) = φ z * φ w) (hone : φ gone = gone) :",
        "    (hmul : ∀ z w, φ (z * w) = φ z * φ w) :",
        "gaussian_ring_endo", "refute"),
    "M24_centralizer_drops_commutation": (
        "    (hsq : M * M = ⟨-(n * n), 0, 0, -(n * n)⟩) (hJ : M * Jz = Jz * M) :",
        "    (hsq : M * M = ⟨-(n * n), 0, 0, -(n * n)⟩) :",
        "realification_centralizer", "refute"),
    "M25_realify_trace_is_complex_trace": (
        "    trace4 (realify A) = 2 * (A.a.re + A.d.re) := by",
        "    trace4 (realify A) = A.a.re + A.d.re := by",
        "realify_laws", "refute"),
    "M26_quarter_step_scale": (
        "      (⟨⟨0, 0, 0, 0⟩, ⟨16, 0, 0, 0⟩, ⟨16, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ : M2 Z8) ∧",
        "      (⟨⟨0, 0, 0, 0⟩, ⟨8, 0, 0, 0⟩, ⟨8, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩⟩ : M2 Z8) ∧",
        "zeta8_quarter_step", "decide"),
    "M27_inner_derivation_drops_leibniz": (
        "theorem inner_derivation (D : Bool → Bool → M2 GaussInt) (hL : Leibniz D) (i j : Bool) :",
        "theorem inner_derivation (D : Bool → Bool → M2 GaussInt) (i j : Bool) :",
        "inner_derivation", "refute"),
    "M28_ring_endo_drops_multiplicativity": (
        "theorem gaussian_ring_endo (φ : GaussInt → GaussInt) (hadd : ∀ z w, φ (z + w) = φ z + φ w)\n"
        "    (hmul : ∀ z w, φ (z * w) = φ z * φ w) (hone : φ gone = gone) :",
        "theorem gaussian_ring_endo (φ : GaussInt → GaussInt) (hadd : ∀ z w, φ (z + w) = φ z + φ w)\n"
        "    (hone : φ gone = gone) :",
        "gaussian_ring_endo", "refute"),
    "M29_f3_unitary_drops_nonzero_scale": (
        "theorem f3_not_induced_by_unitary (W : M2 GaussInt) (n : Int) (hn : n ≠ 0)\n",
        "theorem f3_not_induced_by_unitary (W : M2 GaussInt) (n : Int)\n",
        "f3_not_induced_by_unitary", "refute"),
    "M30_condConj_le_branch": (
        "    ip x y = ⟨0, 0⟩ ↔ ip (condConj x) (condConj y) = ⟨0, 0⟩ := by",
        "    ip x y = ⟨0, 0⟩ ↔ ip (if x.1.norm ≤ x.2.norm then conjV x else x)\n"
        "      (if y.1.norm ≤ y.2.norm then conjV y else y) = ⟨0, 0⟩ := by",
        "condConj_orthogonality", "refute"),
    "M31_scaled_hadamard_not_unitary": (
        "    (M2.smul s F3).adj * M2.smul s F3 ≠ M2.smul ⟨n * n, 0⟩ idG := by",
        "    (M2.smul s ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩).adj * M2.smul s ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩ ≠\n"
        "      M2.smul ⟨n * n, 0⟩ idG := by",
        "scaled_f3_not_unitary", "refute"),
}

# Each entry: `example (H : <mutated statement>) : False`, checked on the unmutated module.
REFUTATIONS = {
    "M3_rational_root_drops_nonzero_scale": """
example (H : ∀ (M : M2 Int) (n : Int), M * M ≠ scaledSwapZ (n * n)) : False :=
  H ⟨0, 0, 0, 0⟩ 0 (by decide)
""",
    "M5_root_census_drops_nonzero_scale": """
example (H : ∀ (W : M2 GaussInt) (n : Int), W * W = scaledSwapG (n * n) →
    M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep1 ∨ M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep2 ∨
    M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep3 ∨ M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep4) :
    False := by
  have := H ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ 0 (by decide)
  revert this; decide
""",
    "M6_root_census_three_roots": """
example (H : ∀ (W : M2 GaussInt) (n : Int), n ≠ 0 → W * W = scaledSwapG (n * n) →
    M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep1 ∨ M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep2 ∨
    M2.smul ⟨2, 0⟩ W = M2.smul ⟨n, 0⟩ halfStep3) : False := by
  have := H halfStep4 2 (by decide) (by decide)
  revert this; decide
""",
    "M8_unitary_hypothesis_dropped": """
example (H : ∀ (W : M2 GaussInt) (n : Int), n ≠ 0 →
    ¬ ∀ x : V2, Par (mulVecG W x) (mulVecG F3 x)) : False := by
  apply H F3 1 (by decide)
  intro x
  generalize mulVecG F3 x = u
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := u
  simp only [Par]; gi_unfold; exact ⟨by zring, by zring⟩
""",
    "M9_antilinear_nonzero_dropped": """
example (H : ∀ (W : M2 GaussInt), ¬ ∀ x : V2, Par (mulVecG W (conjV x)) (mulVecG F3 x)) :
    False := by
  apply H zeroM
  intro x
  generalize mulVecG F3 x = u
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := u
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
  simp only [Par, mulVecG, conjV, zeroM, GaussInt.conj]; gi_unfold; exact ⟨by lin, by lin⟩
""",
    "M10_calibration_drops_pair_test": """
example (H : ∀ (F : M2 GaussInt), ip (mulVecG F e0) (mulVecG F e1) = ⟨0, 0⟩ →
    F.adj * F = M2.smul ⟨vnorm (mulVecG F e0), 0⟩ idG) : False := by
  have := H stretch (by decide)
  revert this; decide
""",
    "M11_real_probe_allows_imaginary": """
example (H : ∀ (p x : V2), p.1.im = 0 → tpNum p (condConj x) = tpNum p x) : False := by
  have := H vecA vecA rfl
  revert this; decide
""",
    "M12_orthogonality_strengthened_to_inner_product": """
example (H : ∀ (x y : V2), ip x y = ip (condConj x) (condConj y)) : False := by
  have := H vecA vecB
  revert this; decide
""",
    "M14_ray_map_fixes_rays": """
example (H : ∀ (s : GaussInt) (x : V2), Par (condConj (s * x.1, s * x.2)) x) : False := by
  have := H ⟨1, 0⟩ vecA
  revert this; decide
""",
    "M15_mass_shadow_drops_nonnegativity": """
example (H : ∀ (w : Int × Int), 0 ≤ w.1 →
    (collapseMass w).1 + (collapseMass w).2 = w.1 + w.2 ∧
    0 ≤ (collapseMass w).1 ∧ 0 ≤ (collapseMass w).2) : False := by
  have := (H (0, -1) (by decide)).2.1
  revert this; decide
""",
    "M16_census_drops_reversibility": """
example (H : ∀ (f g : Bool × Bool → Bool × Bool), (∀ q, (f (q, false)).1 = collapse q) →
    ∃ p u : Bool, ∀ x, f x = dilation p u x) : False := by
  obtain ⟨p, u, h⟩ := H (fun _ => (false, false)) id (fun q => by cases q <;> rfl)
  have h1 := h (false, false)
  have h2 := h (true, false)
  revert h1 h2
  cases p <;> cases u <;> decide
""",
    "M17_census_two_dilations": """
example (H : ∀ (f g : Bool × Bool → Bool × Bool), (∀ x, g (f x) = x) →
    (∀ q, (f (q, false)).1 = collapse q) → ∃ p : Bool, ∀ x, f x = dilation p p x) : False := by
  obtain ⟨p, h⟩ := H (dilation false true) (dilationInv false true)
    (fun x => by obtain ⟨a, b⟩ := x; exact (four_dilations.1 false true a b).1)
    (fun q => four_dilations.2.1 false true q)
  have h1 := h (false, false)
  have h2 := h (false, true)
  revert h1 h2
  cases p <;> decide
""",
    "M18_inner_derivation_sign": """
example (H : ∀ (D : Bool → Bool → M2 GaussInt), Leibniz D → ∀ i j : Bool,
    D i j = unitM i j * innerS D - innerS D * unitM i j) : False := by
  have := H _ commutator_is_derivation false false
  revert this; decide
""",
    "M19_hamiltonian_drops_star": """
example (H : ∀ (D : Bool → Bool → M2 GaussInt), Leibniz D →
    (M2.smul gI (innerS D - (innerS D).adj)).adj = M2.smul gI (innerS D - (innerS D).adj) ∧
    ∀ i j, M2.smul ⟨2, 0⟩ (D i j) =
      M2.smul ⟨0, -1⟩ (M2.smul gI (innerS D - (innerS D).adj) * unitM i j -
        unitM i j * M2.smul gI (innerS D - (innerS D).adj))) : False := by
  -- ad(E_00) is a derivation but not a star-derivation: E_00 + E_00^H is not scalar
  have hL : Leibniz (fun i j => unitM false false * unitM i j - unitM i j * unitM false false) := by
    unfold Leibniz; decide
  have := (H _ hL).2 false true
  revert this; decide
""",
    "M20_hamiltonian_unique_drops_hermitian": """
example (H : ∀ (H1 H2 : M2 GaussInt), H2.adj = H2 →
    (∀ i j, H1 * unitM i j - unitM i j * H1 = H2 * unitM i j - unitM i j * H2) →
    ∃ r : Int, H1 - H2 = M2.smul ⟨r, 0⟩ idG) : False := by
  obtain ⟨r, hr⟩ := H ⟨gI, gzero, gzero, gI⟩ zeroM (by decide) (fun i j => by cases i <;> cases j <;> decide)
  have := congrArg (fun M : M2 GaussInt => M.a.im) hr
  simp only [gI, gzero, zeroM, idG, m2sub_def, M2.smul, gsub_def, gmul_def] at this
  omega
""",
    "M21_split_dual_drops_nonzero_scale": """
example (H : ∀ (x : Int × Int) (n : Int),
    splitMul x x ≠ (-(n * n), 0) ∧ dualMul x x ≠ (-(n * n), 0)) : False :=
  (H (0, 0) 0).1 (by decide)
""",
    "M22_embedding_additive_for_products": """
example (H : ∀ (z w : GaussInt), cx (z * w) = cx z + cx w) : False := by
  have := H gone gone
  revert this; decide
""",
    "M23_ring_endo_drops_unit": """
example (H : ∀ (φ : GaussInt → GaussInt), (∀ z w, φ (z + w) = φ z + φ w) →
    (∀ z w, φ (z * w) = φ z * φ w) → (∀ z, φ z = z) ∨ (∀ z, φ z = z.conj)) : False := by
  rcases H (fun _ => gzero) (fun _ _ => by decide) (fun _ _ => by decide) with h | h
  · have := h gone; revert this; decide
  · have := h gone; revert this; decide
""",
    "M24_centralizer_drops_commutation": """
example (H : ∀ (M : M2 Int) (n : Int), n ≠ 0 → M * M = ⟨-(n * n), 0, 0, -(n * n)⟩ →
    M = ⟨0, -n, n, 0⟩ ∨ M = ⟨0, n, -n, 0⟩) : False := by
  have := H ⟨1, -2, 1, -1⟩ 1 (by decide) (by decide)
  revert this; decide
""",
    "M25_realify_trace_is_complex_trace": """
example (H : ∀ (A B : M2 GaussInt),
    realify (A * B) = realify A * realify B ∧
    realify A.adj = blockTranspose (realify A) ∧
    realify (M2.smul gI A) = blockJ * realify A ∧
    trace4 (realify A) = A.a.re + A.d.re) : False := by
  have := (H idG idG).2.2.2
  revert this; decide
""",
    "M27_inner_derivation_drops_leibniz": """
example (H : ∀ (D : Bool → Bool → M2 GaussInt) (i j : Bool),
    D i j = innerS D * unitM i j - unitM i j * innerS D) : False := by
  have := H (fun _ _ => unitM false false) false false
  revert this; decide
""",
    "M28_ring_endo_drops_multiplicativity": """
example (H : ∀ (φ : GaussInt → GaussInt), (∀ z w, φ (z + w) = φ z + φ w) → φ gone = gone →
    (∀ z, φ z = z) ∨ (∀ z, φ z = z.conj)) : False := by
  -- a + b i ↦ a + 2 b i is additive and unital but not multiplicative
  rcases H (fun z => ⟨z.re, 2 * z.im⟩)
      (fun z w => by gi_unfold; refine ⟨?_, ?_⟩ <;> first | trivial | omega) (by decide) with h | h
  · have := h gI; revert this; decide
  · have := h gI; revert this; decide
""",
    "M29_f3_unitary_drops_nonzero_scale": """
example (H : ∀ (W : M2 GaussInt) (n : Int), W.adj * W = M2.smul ⟨n * n, 0⟩ idG →
    ¬ ∀ x : V2, Par (mulVecG W x) (mulVecG F3 x)) : False := by
  -- W = 0 with n = 0 sends every vector onto the ray of its image
  apply H zeroM 0 (by decide)
  intro x
  obtain ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩ := x
  simp only [Par, mulVecG, zeroM, F3]; gi_unfold; exact ⟨by lin, by lin⟩
""",
    "M30_condConj_le_branch": """
example (H : ∀ x y : V2, ip x y = ⟨0, 0⟩ ↔ ip (if x.1.norm ≤ x.2.norm then conjV x else x)
      (if y.1.norm ≤ y.2.norm then conjV y else y) = ⟨0, 0⟩) : False := by
  -- the ≤ branch is not symmetric under orthogonal complement
  have := (H (⟨1, 0⟩, ⟨0, 2⟩) (⟨0, 2⟩, ⟨1, 0⟩)).mp (by decide)
  revert this; decide
""",
    "M31_scaled_hadamard_not_unitary": """
example (H : ∀ (s : GaussInt) (n : Int), n ≠ 0 →
    (M2.smul s ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩).adj * M2.smul s ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩ ≠
      M2.smul ⟨n * n, 0⟩ idG) : False :=
  -- the Hadamard has Gram 2 I and 2 = 1 + 1 is a norm: s = 1 + i, n = 2
  H ⟨1, 1⟩ 2 (by decide) (by decide)
""",
}

DECL_START = re.compile(r"^(?:private theorem|theorem|def|abbrev|example|instance|structure|macro|scoped instance)\s+(\S*)")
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
class DropOneImportsMutationTests(unittest.TestCase):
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
        marker = "end WitnessedDifference.DropOneImports"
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
            path = tmp / "DropOneImportsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  timeout=900,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
