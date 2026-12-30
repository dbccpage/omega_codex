import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.BusemannPairing
import Gln.ForMathlib.CatZeroCone.Opposite

open CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {C : Type*} [CatZeroCone C] (B : BusemannPairing C 1) {I o x x' y y' : C}

theorem mul_pair_add_inner_sub_le (v y o : C) (t : ℝ≥0) :
    t * (B.pair v y + ⟪v, o⟫ - B.pair v (y ∔ o)) ≤ B.pair o y - ⟪o, y⟫ + t ^ 2 * ‖v‖ ^ 2 / 2 := by
  have h₁ := B.two_directions o (t • v) (y ∔ o) y
  have h₂ := B.defect_le_dist_sq (y ∔ o) y
  rw [B.smul_left, B.smul_left, dist_comm, dist_sq_eq, EuclideanCone.norm_smul,
    EuclideanCone.inner_smul_left] at h₁
  rw [dist_comm, dist_self_coneAdd] at h₂
  linarith [B.inner_le o (y ∔ o), inner_add_inner_le o y o, inner_self o]

theorem inner_eq_of_coneAdd_eq (eq : y ∔ o = x ∔ o) : ⟪o, y⟫ = ⟪o, x⟫ := by
  have := congrArg (⟪o, ·⟫) eq
  simpa only [← coneAdd_comm o, inner_self_coneAdd, add_right_inj] using this

theorem norm_sq_le_pair_add (opposite : IsOpposite I o) (central : ∀ w, B.pair I w + B.pair o w ≤ 0)
    (hx : Splits I o x) (hx' : Splits I o x') (norms : ‖x‖ ^ 2 = ‖x'‖ ^ 2) (masses : ⟪x, I⟫ = ⟪x', I⟫)
    (eq : y ∔ o = x ∔ o) (eq' : y' ∔ o = x' ∔ o) (same : ∀ v, B.pair v y = B.pair v y') {δ : ℝ} (pos : 0 < δ)
    (contact : B.pair o y ≤ ⟪o, x⟫ + δ ^ 4) : ‖x'‖ ^ 2 ≤ B.pair x' x + δ * (1 + (‖x'‖ + ‖I‖) ^ 2) := by
  lift δ to ℝ≥0 using pos.le
  have defect : B.defect (x' ∔ o) (x ∔ o) ≤ δ ^ 2 * (1 + ‖x' ∔ o‖ ^ 2 / 2) := by
    have h₁ := mul_pair_add_inner_sub_le B (x' ∔ o) y o (δ ^ 2)
    have h₂ := norm_coneAdd_sq_eq_inner_add_inner y' o
    have h₃ : ‖x ∔ o‖ ^ 2 = ‖x' ∔ o‖ ^ 2 := by
      rw [norm_coneAdd_sq, norm_coneAdd_sq, hx.inner_eq_neg, hx'.inner_eq_neg, norms, masses]
    rw [same, eq, inner_eq_of_coneAdd_eq eq, NNReal.coe_pow] at h₁
    rw [eq'] at h₂
    refine le_trans (b := B.pair (x' ∔ o) y' + ⟪x' ∔ o, o⟫ - B.pair (x' ∔ o) (x ∔ o)) ?_
      (le_of_mul_le_mul_left (by linarith) (pow_pos pos 2))
    rw [BusemannPairing.defect]
    linarith [B.inner_le (x' ∔ o) y']
  have close : B.pair x' (x' ∔ o) - B.pair x' (x ∔ o) ≤ δ * (1 + ‖x' ∔ o‖ ^ 2 / 2 + ‖x'‖ ^ 2 / 2) := by
    have := B.two_directions (δ • x') 0 (x' ∔ o) (x ∔ o)
    rw [B.smul_left, B.smul_left, B.zero_left, B.zero_left, ← norm_def, EuclideanCone.norm_smul] at this
    exact le_of_mul_le_mul_left (by linarith) pos
  have cancel := B.pair_add_inner_le_pair_coneAdd_of_pair_le (w := I) (x := x ∔ o) x' (by
    linarith [central (x ∔ o), B.inner_le o (x ∔ o), (hx.coneAdd opposite opposite.splits_right).inner_eq_neg,
      inner_comm I (x ∔ o), inner_comm o (x ∔ o)])
  rw [hx.symm.coneAdd_coneAdd_eq_self opposite.symm, inner_comm] at cancel
  have short : 1 + ‖x' ∔ o‖ ^ 2 / 2 + ‖x'‖ ^ 2 / 2 ≤ 1 + (‖x'‖ + ‖I‖) ^ 2 := by
    have := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm_coneAdd_le x' o) 2
    rw [opposite.norm_eq] at this
    nlinarith [EuclideanCone.norm_nonneg x', EuclideanCone.norm_nonneg I]
  linarith [B.inner_le x' (x' ∔ o), inner_self_coneAdd x' o, hx'.inner_eq_neg,
    mul_le_mul_of_nonneg_left short pos.le]

end FontaineMazurTheory.Gaussian
