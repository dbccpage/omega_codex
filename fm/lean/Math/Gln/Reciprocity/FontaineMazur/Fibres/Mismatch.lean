import Gln.Reciprocity.FontaineMazur.Fibres.Barycentre

noncomputable section

open Finset Real RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {W : Bundle Λ}

section

variable {δ : Λ} (hδ : 0 ≤ δ) (x y : RealFiltration W.Sub)
include hδ

theorem defect_add_defect_eq : defect δ x y + defect δ y x =
    pairing δ x x - pairing δ y x - pairing δ x y + pairing δ y y := by
  simp only [defect, pairing_self hδ]
  ring

variable {x y} in
theorem defect_add_defect_le {x' y' : RealFiltration W.Sub} {ε R : ℝ} (near : dist x x' + dist y y' ≤ ε)
    (hR : dist x' y' ≤ R) : defect δ x y + defect δ y x ≤
      defect δ x' y' + defect δ y' x' + size δ * (ε * (2 * R + ε)) := by
  have four := fun a b c d : RealFiltration W.Sub => abs_le.1 (pairing_four_points_dist hδ a b c d)
  have s := size_nonneg hδ
  have hε : 0 ≤ ε := (add_nonneg dist_nonneg dist_nonneg).trans near
  have t : dist x y + dist x' y' ≤ 2 * R + ε := by linarith [dist_triangle4_right x y x' y']
  have : size δ * ((dist x x' + dist y y') * (dist x y + dist x' y')) ≤ size δ * (ε * (2 * R + ε)) := by
    gcongr
  rw [defect_add_defect_eq hδ, defect_add_defect_eq hδ]
  linarith [(four x y x x').2, (four x y y y').1, (four x x' x' y').2, (four y y' x' y').1]

end

variable {K : Type} [Fintype K] {P : PrimeDepths Λ} {bad : Finset ℕ} {law : ℕ → K → ℝ}
  (V : PlaceDepths P bad law) (p : ℕ) {δ δ' ε R : ℝ} (h : RealFiltration W.Sub)
  (y : K → RealFiltration W.Sub)

theorem mismatch_nonneg (hδ : 0 ≤ δ) : 0 ≤ mismatch V p δ h y :=
  sum_nonneg fun g _ => add_nonneg (defect_nonneg (smul_nonneg hδ (V.nonneg p g)) _ _)
    (defect_nonneg (smul_nonneg hδ (V.nonneg p g)) _ _)

theorem mismatch_translate (hδ : 0 ≤ δ) (c : ℝ) :
    mismatch V p δ (h.translate c) (fun g => (y g).translate c) = mismatch V p δ h y :=
  sum_congr rfl fun g _ => by
    have n := smul_nonneg hδ (V.nonneg p g)
    simp only [defect_add_defect_eq n, pairing_translate_left n, pairing_translate_right n, mean_translate]
    ring

theorem mismatch_smul (hδ : 0 ≤ δ) (a : ℝ≥0) :
    mismatch V p δ (a • h) (fun g => a • y g) = a * mismatch V p (a * δ) h y := by
  rw [mismatch, mismatch, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  have n := smul_nonneg hδ (V.nonneg p g)
  simp only [defect, pairing_smul_left n]
  simp only [pairing_smul_right n, EuclideanCone.norm_smul, smul_smul, size_smul]
  ring

theorem mismatch_le_of_depth_le (hδ : 0 ≤ δ) (pos : 0 < δ') (le : δ ≤ δ') :
    mismatch V p δ h y ≤ δ / δ' * mismatch V p δ' h y := by
  obtain ⟨t, rfl⟩ : ∃ t, δ = t * δ' := ⟨δ / δ', by field_simp⟩
  rw [mismatch, mismatch, mul_sum, mul_div_cancel_right₀ _ pos.ne']
  refine sum_le_sum fun g _ => ?_
  have key := fun a b : RealFiltration W.Sub => mul_pairing_le_pairing_smul
    (smul_nonneg pos.le (V.nonneg p g)) a b (t := t) (by nlinarith) (by nlinarith)
  simp only [defect, size_smul, smul_smul] at key ⊢
  linarith [key h (y g), key (y g) h]

variable {h y} {h' : RealFiltration W.Sub} {y' : K → RealFiltration W.Sub} [Nonempty K]

theorem mismatch_le_add (hδ : 0 ≤ δ) (near : ∀ g, dist h h' + dist (y g) (y' g) ≤ ε)
    (hR : ∀ g, dist h' (y' g) ≤ R) :
    mismatch V p δ h y ≤ mismatch V p δ h' y' + δ * log p * (ε * (2 * R + ε)) := by
  obtain ⟨g₀⟩ := ‹Nonempty K›
  have hε : 0 ≤ ε := (add_nonneg dist_nonneg dist_nonneg).trans (near g₀)
  have hR' : 0 ≤ R := dist_nonneg.trans (hR g₀)
  refine (sum_le_sum fun g _ =>
    defect_add_defect_le (smul_nonneg hδ (V.nonneg p g)) (near g) (hR g)).trans ?_
  rw [sum_add_distrib, ← sum_mul, mismatch]
  simp only [size_smul, ← mul_sum]
  gcongr
  exact sum_size_places_le V p

theorem mismatch_le_of_affine {d : ℝ≥0} {a : ℝ} (hδ : 0 ≤ δ) (pos : 0 < δ') (le : δ ≤ δ')
    (norm : ‖h'‖ ≤ 1) (norms : ∀ g, ‖y' g‖ ≤ 1) (small : ε ≤ d)
    (near : dist h ((d • h').translate a) ≤ ε) (nears : ∀ g, dist (y g) ((d • y' g).translate a) ≤ ε) :
    mismatch V p δ h y ≤ δ / δ' * d * mismatch V p (d * δ') h' y' + δ * log p * (12 * d * ε) := by
  have hε : 0 ≤ ε := dist_nonneg.trans near
  refine (mismatch_le_add V p hδ (R := d * 2) (fun g => add_le_add near (nears g)) fun g => ?_).trans
    (add_le_add ?_ ?_)
  · rw [dist_translate_translate, EuclideanCone.dist_smul_smul]
    gcongr
    exact (dist_triangle_right _ _ 0).trans ((add_le_add norm (norms g)).trans (by norm_num))
  · rw [mismatch_translate V p _ _ hδ, mul_assoc, ← mismatch_smul V p _ _ pos.le]
    exact mismatch_le_of_depth_le V p _ _ hδ pos le
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

end FontaineMazurTheory.Fibres
