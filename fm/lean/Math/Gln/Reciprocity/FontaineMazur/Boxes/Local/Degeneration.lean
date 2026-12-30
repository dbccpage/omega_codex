import Gln.Reciprocity.FontaineMazur.Boxes.Local.LocalDistance

noncomputable section

open Finset Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Traces

variable {Ω α α' : Type} [Finite Ω] [Nonempty Ω]

namespace Points.Pairing

variable {P : Points} (β : P.Pairing) {m m' x x' x₀ x₀' y : P.Point Ω}

theorem le_pair_coneAdd_add (m x y : P.Point Ω) :
    β.pair y x + ⟪y, m⟫ ≤ β.pair y (x ∔ m) + ‖y‖ * √(2 * (β.pair m x - ⟪m, x⟫)) := by
  rw [← sub_le_iff_le_add']
  refine le_mul_of_forall_two_mul_le_sq_add_sq (EuclideanCone.norm_nonneg _) (sqrt_nonneg _) fun θ => ?_
  rw [sq_sqrt (by linarith [β.inner_le_pair m x])]
  have four := β.four_points_dist m (θ • y) (x ∔ m) x
  have low := β.inner_le_pair m (x ∔ m)
  have far := dist_sq_eq m (θ • y)
  rw [dist_comm _ x, dist_self_coneAdd, smul_pair, smul_pair] at four
  rw [EuclideanCone.norm_smul, EuclideanCone.inner_smul_right, EuclideanCone.inner_comm] at far
  nlinarith [inner_add_inner_le m x m, EuclideanCone.inner_self m, sq_nonneg (dist m (θ • y) - ‖m‖)]

theorem pair_add_pair_le_coneAdd (h : ∀ R : ℝ≥0, β.pair y (R • m) ≤ R * ⟪y, m⟫) (x : P.Point Ω) :
    β.pair y x + β.pair m x ≤ β.pair (y ∔ m) x := by
  rw [← sub_nonpos, ← zero_mul ‖x‖]
  refine le_mul_of_forall_two_mul_le_sq_add_sq le_rfl (EuclideanCone.norm_nonneg _) fun R => ?_
  have four := β.four_points (y ∔ m) y (R • m) x
  have low := β.inner_le_pair (y ∔ m) (R • m)
  have far := β.dis_sq_eq_norm_sq_add_sub_pair (R • m) x
  rw [dist_comm, dist_self_coneAdd] at four
  rw [EuclideanCone.norm_smul, smul_pair] at far
  have add : ⟪y ∔ m, m⟫ = ‖m‖ ^ 2 + ⟪y, m⟫ := by
    rw [EuclideanCone.inner_comm, coneAdd_comm, inner_self_coneAdd, EuclideanCone.inner_comm]
  rw [EuclideanCone.inner_smul_right, add] at low
  have : R * ‖m‖ ^ 2 - (β.pair (y ∔ m) x - β.pair y x) ≤ ‖m‖ * β.dis (R • m) x := by linarith [h R]
  nlinarith [mul_le_mul_of_nonneg_left this R.coe_nonneg, sq_nonneg (R * ‖m‖ - β.dis (R • m) x)]

structure Opposed (m m' : P.Point Ω) : Prop where
  isOpposite : IsOpposite m m'
  nonpos : ∀ x, β.pair m x + β.pair m' x ≤ 0

theorem opposed_of_isFrame [β.IsLocal] {Z : Ω → α} {W : Ω → α'} (h : IsFrame Z W) :
    β.Opposed (P.info Z) (P.noise W) := ⟨P.isOpposite_info_infoSubWhole_for_noise h, β.pair_info_add_pair_noise h⟩

variable (Ω) in
theorem opposed_whole [β.IsLocal] : β.Opposed (P.whole Ω) (P.neg Ω) := ⟨P.isOpposite Ω, by simp⟩

def degenerationError (m x x₀ : P.Point Ω) : ℝ := dist (x ∔ m) (x₀ ∔ m) + 2 * √(β.pair m x - ⟪m, x⟫)

theorem degenerationError_nonneg (m x x₀ : P.Point Ω) : 0 ≤ β.degenerationError m x x₀ := by unfold degenerationError; positivity

@[simp] theorem degenerationError_relabel {A : Type} [Finite A] [Nonempty A] (e : Ω ≃ A) (m x x₀) :
    β.degenerationError (P.relabel e m) (P.relabel e x) (P.relabel e x₀) = β.degenerationError m x x₀ := by
  simp [degenerationError, ← relabel_coneAdd]

namespace Opposed

variable {β} (h : β.Opposed m m')
include h

theorem symm : β.Opposed m' m := ⟨h.1.symm, fun x => by linarith [h.2 x]⟩

theorem smul (a : ℝ≥0) : β.Opposed (a • m) (a • m') :=
  ⟨h.1.smul a, fun x => by
    simpa [← mul_add] using mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg (h.2 x)⟩

theorem relabel {A : Type} [Finite A] [Nonempty A] (e : Ω ≃ A) :
    β.Opposed (P.relabel e m) (P.relabel e m') :=
  ⟨(P.isConeEmbedding_relabel e).isOpposite h.1, (P.relabel_surjective e).forall.2 (by simpa using h.2)⟩

theorem pair_le_neg_inner (x) : β.pair m x ≤ -⟪m', x⟫ := by linarith [h.2 x, β.inner_le_pair m' x]

theorem pair_eq (hx : Splits m m' x) : β.pair m x = ⟪m, x⟫ :=
  le_antisymm (by simpa [← EuclideanCone.inner_comm x, hx.inner_eq_neg] using h.pair_le_neg_inner x)
    (β.inner_le_pair _ _)

theorem pair_coneAdd_le (hx : Splits m m' x) (y) : β.pair y (x ∔ m) ≤ β.pair y x - ⟪y, m'⟫ := by
  have := β.le_pair_coneAdd (h.symm.pair_eq (hx.coneAdd h.1 h.1.splits_left).symm).le y
  rw [hx.coneAdd_coneAdd_eq_self h.1] at this
  linarith

theorem pair_coneAdd (hy : Splits m m' y) (hx : Splits m m' x) :
    β.pair y (x ∔ m) = β.pair y x + ⟪y, m⟫ :=
  le_antisymm (by simpa [hy.inner_eq_neg] using h.pair_coneAdd_le hx y)
    (β.le_pair_coneAdd (h.pair_eq hx).le y)

theorem le_coneAdd_pair (hy : Splits m m' y) (x) : β.pair y x + β.pair m x ≤ β.pair (y ∔ m) x :=
  β.pair_add_pair_le_coneAdd (fun R => le_of_eq (by
    simpa [EuclideanCone.inner_smul_right] using
      (h.smul R).pair_coneAdd (x := 0) (hy.smul_pair R) (by simp [Splits]))) x

theorem coneAdd_pair (hy : Splits m m' y) (hx : Splits m m' x) :
    β.pair (y ∔ m) x = β.pair y x + ⟪m, x⟫ := by
  have := h.symm.le_coneAdd_pair (hy.coneAdd h.1 h.1.splits_left).symm x
  rw [hy.coneAdd_coneAdd_eq_self h.1, h.symm.pair_eq hx.symm, EuclideanCone.inner_comm, hx.inner_eq_neg,
    EuclideanCone.inner_comm] at this
  linarith [h.le_coneAdd_pair hy x, h.pair_eq hx]

theorem pair_le_pair_add_norm_mul_slip (hy : Splits m m' y) (hx : Splits m m' x₀) (x) :
    β.pair y x ≤ β.pair y x₀ + ‖y‖ * β.degenerationError m x x₀ := by
  have e := sub_nonneg.2 (β.inner_le_pair m x)
  have root : √(2 * (β.pair m x - ⟪m, x⟫)) ≤ 2 * √(β.pair m x - ⟪m, x⟫) := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt e]; linarith
  unfold degenerationError
  linarith [β.le_pair_coneAdd_add m x y, le_of_abs_le (β.abs_pair_sub_le_right y (x ∔ m) (x₀ ∔ m)),
    h.pair_coneAdd hy hx, mul_le_mul_of_nonneg_left root (EuclideanCone.norm_nonneg y)]

theorem abs_pair_sub_far_le (hy : Splits m m' y) (hx : Splits m m' x₀) (x) {R : ℝ≥0} (pos : 0 < R) :
    |β.pair y x₀ - (β.pair (y ∔ R • m) x - R * β.pair m x)| ≤
      ‖y‖ * dist (x ∔ m) (x₀ ∔ m) + R * (β.pair m x - ⟪m, x⟫) + ‖y‖ ^ 2 / (2 * R) := by
  have split := hx.coneAdd h.1 h.1.splits_left
  have first := (h.smul R).coneAdd_pair (hy.smul_pair R) (split.smul_pair R)
  rw [h.pair_coneAdd hy hx, CatZeroCone.inner_smul_left, ← h.pair_eq split] at first
  have a := β.four_points_dist (y ∔ R • m) (R • m) (x ∔ m) (x₀ ∔ m)
  have b := β.four_points_dist (y ∔ R • m) (R • m) (x₀ ∔ m) (x ∔ m)
  rw [dist_comm (x₀ ∔ m)] at b
  have low : ‖m‖ ^ 2 + ⟪m, x⟫ ≤ β.pair m (x ∔ m) := by
    linarith [β.inner_le_pair m (x ∔ m), inner_add_inner_le m x m, EuclideanCone.inner_self m]
  have up := le_of_abs_le (β.abs_pair_sub_le_right (y ∔ R • m) (x ∔ m) x)
  have down := β.four_points_dist (R • m ∔ R • m) (y ∔ R • m) (x ∔ m) x
  rw [dist_comm _ x, dist_self_coneAdd] at up down
  replace down := down.trans
    (mul_le_mul_of_nonneg_right (dist_coneAdd_right_le _ _ _) (EuclideanCone.norm_nonneg m))
  simp only [smul_coneAdd_smul, smul_pair, dist_coneAdd_self, NNReal.coe_add] at a b down
  have far := dist_smul_mul_le (le_refl ‖m‖) y pos
  rw [dist_comm, EuclideanCone.inner_comm] at far
  have := mul_le_mul_of_nonneg_left low R.coe_nonneg
  rw [abs_le]
  constructor <;> linarith [norm_coneAdd_smul_mul_norm_le y m pos.ne']

theorem pair_le_add_gap (hy : Splits m m' y) (hx : Splits m m' x₀) (hx' : Splits m m' x₀') (x x') :
    β.pair y x₀ ≤ β.pair y x₀' + ‖y‖ * (β.gap x x' + β.degenerationError m x x₀ + β.degenerationError m x' x₀') := by
  have e := sq_sqrt (sub_nonneg.2 (β.inner_le_pair m x))
  have e' := sq_sqrt (sub_nonneg.2 (β.inner_le_pair m x'))
  suffices (β.pair y x₀ - β.pair y x₀' -
      ‖y‖ * (β.gap x x' + dist (x ∔ m) (x₀ ∔ m) + dist (x' ∔ m) (x₀' ∔ m))) / 2 ≤
      (√(β.pair m x - ⟪m, x⟫) + √(β.pair m x' - ⟪m, x'⟫)) * ‖y‖ by unfold degenerationError; linarith
  refine le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (EuclideanCone.norm_nonneg _) fun R => ?_
  obtain rfl | pos := eq_zero_or_pos R
  · simp [sq_nonneg]
  have a := le_of_abs_le (h.abs_pair_sub_far_le hy hx x pos)
  have b := neg_le_of_abs_le (h.abs_pair_sub_far_le hy hx' x' pos)
  have c := le_of_abs_le (β.abs_four_points_gap (y ∔ R • m) (R • m) x x')
  simp only [smul_pair, dist_coneAdd_self] at c
  have cancel : R * (‖y‖ ^ 2 / (2 * R)) = ‖y‖ ^ 2 / 2 := by field_simp
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) c) R.coe_nonneg
  rw [mul_pow, add_sq, e, e']
  linarith [show 0 ≤ (R : ℝ) ^ 2 * √(β.pair m x - ⟪m, x⟫) * √(β.pair m x' - ⟪m, x'⟫) by positivity]

theorem gap_sq_le (hx : Splits m m' x₀) (hx' : Splits m m' x₀') (x x') :
    β.gap x₀ x₀' ^ 2 ≤ (‖x₀‖ + ‖x₀'‖) * (β.gap x x' + β.degenerationError m x x₀ + β.degenerationError m x' x₀') := by
  have a := h.pair_le_add_gap hx hx hx' x x'
  have b := h.pair_le_add_gap hx' hx' hx x' x
  rw [pair_self] at a b
  rw [gap_comm] at b
  linarith [β.gap_sq_le x₀ x₀']

end Opposed

variable [β.IsLocal] (y x) (a : ℝ≥0)

@[simp] theorem coneAdd_smul_whole_pair : β.pair (y ∔ a • P.whole Ω) x = β.pair y x + a * P.mass x := by
  simp [((β.opposed_whole Ω).smul a).coneAdd_pair ((P.splits y).smul_pair a) ((P.splits x).smul_pair a),
    CatZeroCone.inner_smul_left]

@[simp] theorem coneAdd_whole_pair : β.pair (y ∔ P.whole Ω) x = β.pair y x + P.mass x := by
  simpa using β.coneAdd_smul_whole_pair x y 1

@[simp] theorem coneAdd_neg_pair : β.pair (y ∔ P.neg Ω) x = β.pair y x - P.mass x := by
  rw [eq_sub_iff_add_eq, ← coneAdd_whole_pair, coneAdd_neg_whole]

theorem noise_pair_fibrePoint_eq (Z : Ω → α) (x) : β.pair (P.noise Z) x = β.pair (P.info Z) x - P.mass x :=
  β.coneAdd_neg_pair _ _

@[simp] theorem localDistance_coneAdd_whole (x y : P.Point Ω) : β.dis (x ∔ P.whole Ω) (y ∔ P.whole Ω) = β.dis x y := by
  unfold dis
  congr 1
  simp [norm_coneAdd_sq, P.norm_whole_sq]
  ring

@[simp] theorem localDistance_coneAdd_neg (x y : P.Point Ω) : β.dis (x ∔ P.neg Ω) (y ∔ P.neg Ω) = β.dis x y := by
  rw [← localDistance_coneAdd_whole, coneAdd_neg_whole, coneAdd_neg_whole]

@[simp] theorem gap_coneAdd_neg (x y : P.Point Ω) : β.gap (x ∔ P.neg Ω) (y ∔ P.neg Ω) = β.gap x y :=
  le_antisymm (β.gap_map_le_gap β (· ∔ P.neg Ω) (by simp) _ _)
    (by simpa using β.gap_map_le_gap β (· ∔ P.whole Ω) (by simp) (x ∔ P.neg Ω) (y ∔ P.neg Ω))

@[simp] theorem gap_coneAdd_whole (x y : P.Point Ω) : β.gap (x ∔ P.whole Ω) (y ∔ P.whole Ω) = β.gap x y := by
  rw [← gap_coneAdd_neg, coneAdd_whole_neg, coneAdd_whole_neg]

end Points.Pairing

namespace Model

variable (M : Model) {p : ℕ} (v : M.Place p) (δ : ℝ) {m m' y : M.Point Ω}

theorem opposed (hm : M.HeightLE m 0) (hm' : M.HeightLE m' 0) (h : IsOpposite m m') :
    (M.atDepth v δ).Opposed m m' := ⟨h, M.pair_add_pair_nonpos v δ hm hm' h⟩

theorem constant_smul (hm : M.HeightLE m 0) (a : ℝ≥0) : M.HeightLE (a • m) 0 := by
  simpa using M.height_smul hm a

theorem constant_coneAdd (hm : M.HeightLE m 0) (hm' : M.HeightLE m' 0) : M.HeightLE (m ∔ m') 0 := by
  simpa using M.height_coneAdd hm hm'

theorem constant_sum {A : Type} [Finite A] [Nonempty A] {m' : M.Point A} (hm : M.HeightLE m 0)
    (hm' : M.HeightLE m' 0) : M.HeightLE (M.sum m m') 0 := by
  simpa using M.height_sum hm hm'

theorem le_coneAdd_pair (hy : M.HeightLE y 0) (hm : M.HeightLE m 0) (x) :
    (M.atDepth v δ).pair y x + (M.atDepth v δ).pair m x ≤ (M.atDepth v δ).pair (y ∔ m) x :=
  (M.atDepth v δ).pair_add_pair_le_coneAdd (fun R => by
    rw [M.pair_eq_inner v δ hy (M.constant_smul hm R), EuclideanCone.inner_smul_right]) x

end Model

end FontaineMazurTheory.Traces
