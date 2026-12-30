import Gln.Reciprocity.FontaineMazur.Boxes.Local.Degeneration
import Gln.Reciprocity.FontaineMazur.Traces.Barycentre

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces.Model.IsBarycentre

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {M : Model} {s : Finset ℕ} {B ε c : ℝ}
  {z z' z₀ : ∀ p, M.Place p → M.Point Ω} {η η' η₀ m m' y : M.Point Ω} {a : ∀ p, M.Place p → ℝ≥0} {A : ℝ≥0}
  (h : M.IsBarycentre s B z η)
include h

theorem le_norm_sq_sub (h' : M.IsBarycentre s B z' η') :
    2 * (M.gain s B z' η - M.gain s B z η) + dist η η' ^ 2 ≤ ‖η'‖ ^ 2 - ‖η‖ ^ 2 := by
  linarith [h.le_inner h', dist_sq_eq η η']

theorem norm_sq_sub_le (h' : M.IsBarycentre s B z' η') : ‖η'‖ ^ 2 - ‖η‖ ^ 2 ≤
    2 * (M.gain s B z' η - M.gain s B z η) + (M.integral s fun p v => dist (z p v) (z' p v)) ^ 2 := by
  have four : M.gain s B z η - M.gain s B z η' - (M.gain s B z' η - M.gain s B z' η') ≤
      dist η η' * M.integral s fun p v => dist (z p v) (z' p v) := by
    simp only [gain, ← integral_sub, ← integral_const_mul]
    exact M.integral_mono fun p _ v => Points.Pairing.four_points_dist ..
  have := h'.le_norm_sq_sub h
  rw [dist_comm] at this
  linarith [sq_nonneg (dist η η' - M.integral s fun p v => dist (z p v) (z' p v))]

theorem splits_of_data (hm : M.HeightLE m 0) (hm' : M.HeightLE m' 0) (opposite : IsOpposite m m')
    (split : ∀ p ∈ s, ∀ v, Splits m m' (z p v)) : Splits m m' η := by
  rw [Splits, EuclideanCone.inner_comm η, EuclideanCone.inner_comm η, h.inner_eq hm hm' opposite split,
    h.inner_eq hm' hm opposite.symm fun p hp v => (split p hp v).symm, ← integral_add,
    M.integral_congr (g := fun _ _ => 0) fun p hp v => by
      simpa only [Splits, EuclideanCone.inner_comm (z p v)] using split p hp v]
  simp

theorem expect_pair_sub_inner_le (hm : M.HeightLE m 0) {q : ℕ} (hq : q.Prime) (new : q ∉ s) {δ : ℝ}
    (pos : 0 < δ) : δ * log q * (𝔼 v : M.Place q, (M.atDepth v δ).pair m η - ⟪m, η⟫) ≤
      B * (⟪m, η⟫ - M.integral s fun p v => ⟪m, z p v⟫) := by
  have hB := h.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  set z' : ∀ p, M.Place p → M.Point Ω := fun p v => if p = q then (δ * q / B).toNNReal • η else z p v
  obtain ⟨η', h'⟩ := M.exists_isBarycentre (s := insert q s) (by simpa [hq] using h.prime) hB z'
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, w = δ * log q / B := ⟨⟨δ * log q / B, by positivity⟩, rfl⟩
  have gain_eq (y) : M.gain (insert q s) B z' y =
      w * 𝔼 v : M.Place q, (M.atDepth v δ).pair y η + M.gain s B z y := by
    simp only [gain, integral, sum_insert new]
    congr 1
    · simp only [z', if_true, M.pair_smul, Real.coe_toNNReal (δ * q / B) (by positivity), ← mul_expect, hw,
        show δ * q / B * (B / q) = δ by field_simp]
      field_simp
    · exact sum_congr rfl fun p hp => by simp only [z', if_neg (ne_of_mem_of_not_mem hp new)]
  have low := h.le_inner h'
  have up := h'.le_inner h
  simp only [gain_eq, Points.Pairing.pair_self, Fintype.expect_const] at low up
  have bound := expect_le univ_nonempty fun (v : M.Place q) _ => (M.atDepth v δ).pair_le η' η
  have eq : (1 + w) • η = η' := by
    refine eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_
    rw [EuclideanCone.norm_smul, CatZeroCone.inner_smul_left]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left bound w.coe_nonneg, inner_le_norm_mul_norm η' η,
      mul_le_mul_of_nonneg_left low w.coe_nonneg, sq_nonneg (‖η'‖ - (1 + w) * ‖η‖)]
  have test := h'.gain_le hm
  have plain : (M.integral s fun p v => ⟪m, z p v⟫) ≤ M.gain s B z m :=
    M.integral_mono fun p _ v => Points.Pairing.inner_le_pair ..
  rw [gain_eq, ← eq, EuclideanCone.inner_smul_right, zero_div] at test
  push_cast at test
  rw [show δ * log q = B * w by rw [hw]; field_simp, mul_assoc]
  gcongr B * ?_
  linarith

variable (h₀ : M.IsBarycentre s B z₀ η₀) (hm : M.HeightLE m 0) (hm' : M.HeightLE m' 0)
  (opposite : IsOpposite m m') (split : ∀ p ∈ s, ∀ v, Splits m m' (z₀ p v))
  (near : (M.integral s fun p v => dist (z p v ∔ a p v • m) (z₀ p v ∔ a p v • m)) ≤ ε)
include h₀ hm hm' opposite split near

theorem dist_degenerate_le (hA : (M.integral s fun p v => a p v) ≤ A) : dist (η ∔ A • m) (η₀ ∔ A • m) ≤
    ε + √(2 * A * (⟪m, η⟫ - M.integral s fun p v => ⟪m, z p v⟫)) := by
  obtain ⟨η', h'⟩ := M.exists_isBarycentre h.prime h.pos fun p v => z p v ∔ a p v • m
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (M.integral s fun p v => a p v) = w :=
    ⟨⟨_, M.integral_nonneg fun p _ v => (a p v).coe_nonneg⟩, rfl⟩
  have close := (h'.dist_le (h₀.coneAdd_smul hm hm' opposite split a)).trans near
  rw [hw, Real.toNNReal_coe] at close
  have moved : dist η' η ≤ ‖w • m‖ := by
    simpa only [dist_self_coneAdd, EuclideanCone.norm_smul, integral_mul_const, hw, dist_comm η] using
      h.dist_le h'
  have test : (M.integral s fun p v => ⟪m, z p v⟫) + w * ‖m‖ ^ 2 ≤ ⟪m, η'⟫ := by
    rw [← hw, ← integral_mul_const, ← integral_add]
    refine le_trans (M.integral_mono fun p _ v => ?_) (h'.test hm)
    simpa only [EuclideanCone.inner_smul_right, EuclideanCone.inner_self] using
      inner_add_inner_le m (z p v) (a p v • m)
  have sq := dist_coneAdd_sq_le_of_dist_le moved
  simp only [CatZeroCone.inner_smul_left, EuclideanCone.norm_smul] at sq
  rw [hw] at hA
  have root : dist η' (η ∔ w • m) ≤ √(2 * A * (⟪m, η⟫ - M.integral s fun p v => ⟪m, z p v⟫)) :=
    le_sqrt_of_sq_le (by
      linarith [mul_le_mul_of_nonneg_left test w.coe_nonneg,
        mul_le_mul_of_nonneg_right hA (sub_nonneg.2 (h.test hm))])
  have more : dist (η ∔ A • m) (η₀ ∔ A • m) ≤ dist (η ∔ w • m) (η₀ ∔ w • m) := by
    obtain ⟨d, rfl⟩ := exists_add_of_le (NNReal.coe_le_coe.1 hA)
    simpa only [coneAdd_smul_coneAdd_smul] using dist_coneAdd_right_le (η ∔ w • m) (η₀ ∔ w • m) (d • m)
  linarith [dist_triangle_left (η ∔ w • m) (η₀ ∔ w • m) η']

theorem degenerationError_le (hA : (M.integral s fun p v => a p v) ≤ A) (β : M.Pairing) :
    β.degenerationError (A • m) η η₀ ≤ ε + 4 * √(A * (β.pair m η - M.integral s fun p v => ⟪m, z p v⟫)) := by
  have e₁ := mul_nonneg A.coe_nonneg (sub_nonneg.2 (h.test hm))
  have e₂ := mul_nonneg A.coe_nonneg (sub_nonneg.2 (β.inner_le_pair m η))
  have first : √(2 * A * (⟪m, η⟫ - M.integral s fun p v => ⟪m, z p v⟫)) ≤
      2 * √(A * (β.pair m η - M.integral s fun p v => ⟪m, z p v⟫)) := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by linarith)]; linarith
  have second : √(β.pair (A • m) η - ⟪A • m, η⟫) ≤
      √(A * (β.pair m η - M.integral s fun p v => ⟪m, z p v⟫)) :=
    sqrt_le_sqrt (by rw [β.smul_pair, CatZeroCone.inner_smul_left]; linarith)
  unfold Points.Pairing.degenerationError
  linarith [h.dist_degenerate_le h₀ hm hm' opposite split near hA]

omit h in
theorem gain_le_degenerate (hz : ∀ p ∈ s, ∀ v, M.HeightLE (z p v) 0)
    (hA : (M.integral s fun p v => a p v) = A) (hy : M.HeightLE y c) :
    M.gain s B z y + A * ⟪y, m⟫ ≤ ⟪y, η₀ ∔ A • m⟫ + ‖y‖ * ε + c / B := by
  have test := (h₀.coneAdd_smul hm hm' opposite split a).gain_le hy
  rw [hA, Real.toNNReal_coe] at test
  have : M.gain s B z y + A * ⟪y, m⟫ ≤ M.gain s B (fun p v => z₀ p v ∔ a p v • m) y +
      ‖y‖ * M.integral s fun p v => dist (z p v ∔ a p v • m) (z₀ p v ∔ a p v • m) := by
    rw [← hA, ← integral_mul_const, ← integral_const_mul, gain, gain, ← integral_add, ← integral_add]
    refine M.integral_mono fun p hp v => ?_
    have := M.le_pair_coneAdd v (B / p) (hz p hp v) (M.constant_smul hm (a p v)) y
    rw [EuclideanCone.inner_smul_right] at this
    linarith [le_of_abs_le
      ((M.atDepth v (B / p)).abs_pair_sub_le_right y (z p v ∔ a p v • m) (z₀ p v ∔ a p v • m))]
  linarith [mul_le_mul_of_nonneg_left near (EuclideanCone.norm_nonneg y)]

theorem norm_sq_le_degenerate (hz : ∀ p ∈ s, ∀ v, M.HeightLE (z p v) 0)
    (hA : (M.integral s fun p v => a p v) = A) : ‖η‖ ^ 2 + A * ⟪η, m⟫ ≤ ⟪η, η₀ ∔ A • m⟫ + ‖η‖ * ε := by
  have := h₀.gain_le_degenerate hm hm' opposite split near hz hA h.height
  rw [mul_div_cancel_left₀ _ h.pos.ne'] at this
  linarith

theorem norm_le_degenerate (hz : ∀ p ∈ s, ∀ v, M.HeightLE (z p v) 0) : ‖η‖ ≤ ‖η₀‖ + ε := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ≥0, (M.integral s fun p v => a p v) = w :=
    ⟨⟨_, M.integral_nonneg fun p _ v => (a p v).coe_nonneg⟩, rfl⟩
  have le := inner_sub_inner_le η (η₀ ∔ w • m) (w • m)
  rw [dist_coneAdd_self, EuclideanCone.inner_smul_right] at le
  have hε : 0 ≤ ε := (M.integral_nonneg fun _ _ _ => dist_nonneg).trans near
  by_contra! lt
  nlinarith [h.norm_sq_le_degenerate h₀ hm hm' opposite split near hz hw, EuclideanCone.norm_nonneg η₀]

end FontaineMazurTheory.Traces.Model.IsBarycentre
