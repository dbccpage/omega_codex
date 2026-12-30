import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Height
import Gln.ForMathlib.CatZeroCone.Opposite
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.DisjointDepthLattice

noncomputable section

open Set Filter Topology MetricLattice RealFiltration EuclideanCone
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {E : Bundle Λ} {x y u u' : RealFiltration E.Sub} {h k : ℝ}

section Sum

variable {ι : Type*} {s : Finset ι} {δ : ι → Λ} (apart : Depth.Apart s δ) (z : ι → RealFiltration E.Sub)
include apart

theorem HtLE.coneAdd_sum_pairing [E.IsNeutral] (hx : HtLE x h) (hy : HtLE y k) :
    HtLE (x ∔ y) (h + k + (∑ i ∈ s, pairing (δ i) (x ∔ y) (z i) - ∑ i ∈ s, pairing (δ i) x (z i) -
      ∑ i ∈ s, pairing (δ i) y (z i))) := by
  have lim (w : RealFiltration E.Sub) : Tendsto (fun R : ℝ≥0 => ∑ i ∈ s, pairing (δ i) w ((z i).truncate R))
      atTop (𝓝 (∑ i ∈ s, pairing (δ i) w (z i))) :=
    tendsto_finset_sum _ fun i hi => tendsto_const_nhds.pairing (tendsto_truncate _) (apart.nonneg i hi)
  refine HtLE.of_tendsto tendsto_const_nhds ((((lim _).sub (lim _)).sub (lim _)).const_add _)
    (.of_forall fun R => ?_)
  simpa only [lovasz_vol_dataLat apart fun i _ => (z i).isBounded_truncate R] using
    hx.coneAdd_vol hy (dataLat s δ fun i => (z i).truncate R)

end Sum

variable [E.IsNeutral] {δ δ' : Λ}

theorem HtLE.coneAdd_pairing (hx : HtLE x h) (hy : HtLE y k) (hδ : 0 ≤ δ) (z : RealFiltration E.Sub) :
    HtLE (x ∔ y) (h + k + (pairing δ (x ∔ y) z - pairing δ x z - pairing δ y z)) := by
  simpa using hx.coneAdd_sum_pairing (s := {()}) (δ := fun _ => δ) ⟨fun _ _ => hδ, by simp⟩ (fun _ => z) hy

theorem HtLE.coneAdd_pairing₂ (hx : HtLE x h) (hy : HtLE y k) (disjoint : δ ⊓ δ' = 0)
    (z z' : RealFiltration E.Sub) :
    HtLE (x ∔ y) (h + k + (pairing δ (x ∔ y) z - pairing δ x z - pairing δ y z) +
      (pairing δ' (x ∔ y) z' - pairing δ' x z' - pairing δ' y z')) := by
  have h₀ : 0 ≤ δ := disjoint ▸ inf_le_left
  have h₁ : 0 ≤ δ' := disjoint ▸ inf_le_right
  refine (hx.coneAdd_sum_pairing (s := .univ) (δ := ![δ, δ']) ⟨by simp [h₀, h₁],
    by simp [disjoint, inf_comm δ' δ]⟩ ![z, z'] hy).mono ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

theorem mul_pairing_sub_le_of_htLE (hδ : 0 ≤ δ) (hy : HtLE y k) (hx : HtLE x h) {t : ℝ} (ht : 0 ≤ t) :
    t * (pairing δ y x - size δ * ⟪y, x⟫ - k) ≤ h + size δ * (t ^ 2 * ‖y‖ ^ 2 / 2) := by
  lift t to ℝ≥0 using ht
  have a := ((hy.smul t).coneAdd_pairing hx hδ x).nonneg
  have b := defect_nonneg hδ (t • y ∔ x) x
  rw [pairing_smul_left hδ, pairing_self hδ] at a
  rw [defect, norm_coneAdd_sq, EuclideanCone.norm_smul, CatZeroCone.inner_smul_left] at b
  linarith

theorem pairing_le_of_htLE (hδ : 0 ≤ δ) (hy : HtLE y k) (hx : HtLE x h) :
    pairing δ y x ≤ size δ * ⟪y, x⟫ + k + ‖y‖ * √(size δ * (2 * h)) := by
  have := Real.le_mul_of_forall_two_mul_le_sq_add_sq (c := pairing δ y x - size δ * ⟪y, x⟫ - k)
    (mul_nonneg (EuclideanCone.norm_nonneg y) (Real.sqrt_nonneg (size δ))) (Real.sqrt_nonneg (2 * h)) fun t => by
      rw [mul_pow, mul_pow, Real.sq_sqrt (size_nonneg hδ), Real.sq_sqrt (by linarith [hx.nonneg])]
      linarith [mul_pairing_sub_le_of_htLE hδ hy hx t.coe_nonneg]
  rw [Real.sqrt_mul (size_nonneg hδ)]
  linarith

theorem sum_pairing_sub_le_of_htLE {ι : Type*} {s : Finset ι} {δ : ι → Λ} (apart : Depth.Apart s δ)
    (hy : HtLE y k) (hx : HtLE x h) :
    ∑ i ∈ s, (pairing (δ i) y x - size (δ i) * ⟪y, x⟫) ≤ k + ‖y‖ * √((∑ i ∈ s, size (δ i)) * (2 * h)) := by
  have := pairing_le_of_htLE apart.sum_nonneg hy hx
  rw [apart.map_sum (F := (pairing · y x)) fun _ _ h => pairing_add_depth h y x, size_sum] at this
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith

theorem pairing_le_of_htLE_zero (hδ : 0 ≤ δ) (hy : HtLE y k) (hx : HtLE x 0) :
    pairing δ y x ≤ size δ * ⟪y, x⟫ + k := by simpa using pairing_le_of_htLE hδ hy hx

theorem pairing_eq_inner (hδ : 0 ≤ δ) (hy : HtLE y 0) (hx : HtLE x 0) : pairing δ y x = size δ * ⟪y, x⟫ :=
  le_antisymm (by simpa using pairing_le_of_htLE hδ hy hx) (inner_le_pairing hδ y x)

variable (E) in
theorem dense_htLE : Dense {x : RealFiltration E.Sub | ∃ h, HtLE x h} :=
  Metric.dense_iff.2 fun x _ pos =>
    have ⟨y, h, near, _, _, _, _, ht⟩ := exists_htLE_near x (half_pos pos)
    ⟨y, near.trans_lt (half_lt_self pos), h, ht⟩

theorem exists_pairing_le (y x : RealFiltration E.Sub) {ε : ℝ} (pos : 0 < ε) :
    ∃ C, ∀ δ : Λ, 0 ≤ δ → pairing δ y x ≤ size δ * (⟪y, x⟫ + ε) + C := by
  obtain ⟨⟨y', x'⟩, ⟨⟨k, hy⟩, h, hx⟩, near⟩ := ((dense_htLE E).prod (dense_htLE E)).exists_mem_open
    (U := {p | ⟪p.1, p.2⟫ + ‖x‖ * dist y p.1 + dist p.1 0 * dist x p.2 < ⟪y, x⟫ + ε / 2})
    (isOpen_lt (by fun_prop) continuous_const) ⟨(y, x), by simpa using pos⟩
  change ⟪y', x'⟫ + ‖x‖ * dist y y' + ‖y'‖ * dist x x' < _ at near
  obtain ⟨t, ht, small⟩ := exists_pos_mul_lt pos (‖y'‖ ^ 2)
  refine ⟨k + h / t, fun δ hδ => ?_⟩
  have a : pairing δ y' x' - size δ * ⟪y', x'⟫ - k - size δ * (‖y'‖ ^ 2 * t) / 2 ≤ h / t := by
    rw [le_div_iff₀ ht]; linarith [mul_pairing_sub_le_of_htLE hδ hy hx ht.le]
  linarith [le_of_abs_le (abs_pairing_sub_le hδ y y' x x'), mul_le_mul_of_nonneg_left near.le (size_nonneg hδ),
    mul_le_mul_of_nonneg_left small.le (size_nonneg hδ)]

theorem tendsto_pairing_div_size {ι : Type*} {l : Filter ι} {δ : ι → Λ} (nonneg : ∀ᶠ i in l, 0 ≤ δ i)
    (large : Tendsto (fun i => size (δ i)) l atTop) (y x : RealFiltration E.Sub) :
    Tendsto (fun i => pairing (δ i) y x / size (δ i)) l (𝓝 ⟪y, x⟫) := by
  refine tendsto_order.2 ⟨fun a lt => ?_, fun a lt => ?_⟩
  · filter_upwards [nonneg, large.eventually_gt_atTop 0] with i hδ pos
    exact lt.trans_le ((le_div_iff₀' pos).2 (inner_le_pairing hδ y x))
  · have gap := half_pos (sub_pos.2 lt)
    obtain ⟨C, hC⟩ := exists_pairing_le y x gap
    filter_upwards [nonneg, large.eventually_gt_atTop 0, (large.atTop_mul_const gap).eventually_gt_atTop C]
      with i hδ pos big
    rw [div_lt_iff₀ pos]; linarith [hC _ hδ]

theorem pairing_add_pairing_le (hδ : 0 ≤ δ) (opposite : IsOpposite u u') (hu : HtLE u h) (hu' : HtLE u' k)
    (x : RealFiltration E.Sub) : pairing δ u x + pairing δ u' x ≤ h + k := by
  have := (hu.coneAdd_pairing hu' hδ x).nonneg
  rw [show u ∔ u' = 0 from opposite, pairing_zero_left hδ] at this
  linarith

theorem le_pairing_coneAdd_of_htLE_zero (hδ : 0 ≤ δ) (hx : HtLE x 0) (hu : HtLE u 0)
    (y : RealFiltration E.Sub) : pairing δ y x + size δ * ⟪y, u⟫ ≤ pairing δ y (x ∔ u) := by
  simpa using le_pairing_coneAdd hδ (pairing_le_of_htLE_zero hδ hu hx) y

section Splits

variable (hδ : 0 ≤ δ) (opposite : IsOpposite u u') (hu : HtLE u 0) (hu' : HtLE u' 0) (hx : Splits u u' x)
include hδ opposite hu hu' hx

theorem pairing_eq_inner_of_splits : pairing δ u x = size δ * ⟪u, x⟫ := by
  have a := inner_le_pairing hδ u' x
  rw [EuclideanCone.inner_comm, hx.inner_eq_neg, EuclideanCone.inner_comm] at a
  linarith [pairing_add_pairing_le hδ opposite hu hu' x, inner_le_pairing hδ u x]

theorem le_pairing_coneAdd_of_splits (y : RealFiltration E.Sub) :
    pairing δ y x + size δ * ⟪y, u⟫ ≤ pairing δ y (x ∔ u) := by
  simpa using le_pairing_coneAdd (ε := 0) hδ
    ((pairing_eq_inner_of_splits hδ opposite hu hu' hx).trans_le (add_zero _).ge) y

theorem pairing_coneAdd_right_of_splits (hy : Splits u u' y) :
    pairing δ y (x ∔ u) = pairing δ y x + size δ * ⟪y, u⟫ := by
  have := le_pairing_coneAdd_of_splits hδ opposite.symm hu' hu
    (hx.coneAdd opposite opposite.splits_left).symm y
  rw [hx.coneAdd_coneAdd_eq_self opposite, hy.inner_eq_neg] at this
  linarith [le_pairing_coneAdd_of_splits hδ opposite hu hu' hx y]

theorem pairing_eq_inner_of_splits' : pairing δ x u = size δ * ⟪x, u⟫ := by
  simpa [pairing_zero_right hδ] using
    pairing_coneAdd_right_of_splits (x := 0) hδ opposite hu hu' (by simp [Splits]) hx

private theorem pairing_coneAdd_left_le (hy : Splits u u' y) :
    pairing δ (y ∔ u) x ≤ pairing δ y x + size δ * ⟪x, u⟫ := by
  rw [← sub_nonpos, ← zero_mul √(size δ * ‖x‖ ^ 2)]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq le_rfl (Real.sqrt_nonneg _) fun t => ?_
  have add {w} (hw : Splits u u' w) := pairing_coneAdd_right_of_splits hδ (opposite.smul t)
    (by simpa using hu.smul t) (by simpa using hu'.smul t) (hx.smul_pair t) (hw.smul_pair t)
  have a := le_of_abs_le (abs_pairing_sub_le hδ (y ∔ u) y (x ∔ t • u) (x ∔ t • u))
  have b := two_mul_le_add_sq ‖x ∔ t • u‖ (t * ‖u‖)
  rw [add hy, add (hy.coneAdd opposite opposite.splits_left), dist_self, dist_comm, dist_self_coneAdd,
    EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right, EuclideanCone.inner_comm (y ∔ u),
    hy.inner_left_coneAdd opposite opposite.splits_left, EuclideanCone.inner_comm u y, inner_self] at a
  rw [norm_coneAdd_sq, EuclideanCone.norm_smul, EuclideanCone.inner_smul_right] at b
  rw [Real.sq_sqrt (mul_nonneg (size_nonneg hδ) (sq_nonneg _))]
  linarith [mul_le_mul_of_nonneg_left a t.coe_nonneg, mul_le_mul_of_nonneg_left b (size_nonneg hδ)]

theorem pairing_coneAdd_left_of_splits (hy : Splits u u' y) :
    pairing δ (y ∔ u) x = pairing δ y x + size δ * ⟪u, x⟫ := by
  have := pairing_coneAdd_left_le hδ opposite.symm hu' hu hx.symm (hy.coneAdd opposite opposite.splits_left).symm
  rw [hy.coneAdd_coneAdd_eq_self opposite, hx.inner_eq_neg] at this
  rw [EuclideanCone.inner_comm]
  linarith [pairing_coneAdd_left_le hδ opposite hu hu' hx hy]

theorem defect_coneAdd_of_splits (hy : Splits u u' y) : defect δ (y ∔ u) (x ∔ u) = defect δ y x := by
  rw [defect, defect, pairing_coneAdd_left_of_splits hδ opposite hu hu' (hx.coneAdd opposite opposite.splits_left) hy,
    pairing_coneAdd_right_of_splits hδ opposite hu hu' hx hy, hx.inner_left_coneAdd opposite opposite.splits_left,
    norm_coneAdd_sq, norm_coneAdd_sq, inner_self, EuclideanCone.inner_comm u x]
  ring

end Splits

end FontaineMazurTheory
