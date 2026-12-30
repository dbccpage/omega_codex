import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MeanRadiusDefs

noncomputable section

namespace SteinbergRankThree.Radius
open Set MeasureTheory intervalIntegral

structure Mean (H R : ℝ → ℝ) : Prop where
  integrable (a r) : IntervalIntegrable (fun x => H x / (2 * x ^ 2)) volume a r
  eq (r) : R r = H r / (2 * r) + ∫ x in 0..r, H x / (2 * x ^ 2)

namespace Mean
variable {H R H' R' : ℝ → ℝ} {a r c s : ℝ}

theorem sq : Mean (fun x => x ^ 2) fun x => x := by
  have e : (fun x : ℝ => x ^ 2 / (2 * x ^ 2)) =ᵐ[volume] fun _ => 1 / 2 := (Measure.ae_ne volume 0).mono fun x z => by field_simp
  refine ⟨fun a r => intervalIntegrable_const.congr_ae (ae_restrict_of_ae e.symm), fun r => ?_⟩
  rw [intervalIntegral.integral_congr_ae (e.mono fun _ h _ => h), intervalIntegral.integral_const, smul_eq_mul]
  obtain rfl | z := eq_or_ne r 0
  · simp
  · field_simp; ring

variable (m : Mean H R)
include m

theorem add (m' : Mean H' R') : Mean (fun x => H x + H' x) fun x => R x + R' x :=
  ⟨fun a r => by simpa only [add_div] using (m.1 a r).add (m'.1 a r), fun r => by
    simp only [add_div]; rw [integral_add (m.1 ..) (m'.1 ..), m.eq, m'.eq]; ring⟩

theorem mul (c : ℝ) : Mean (fun x => c * H x) fun x => c * R x :=
  ⟨fun a r => by simpa only [mul_div_assoc] using (m.1 a r).const_mul c, fun r => by
    simp only [mul_div_assoc, intervalIntegral.integral_const_mul, m.eq, mul_add]⟩

theorem sub_mono (m' : Mean H' R') (l : 0 ≤ r) (h : ∀ x ∈ Icc 0 r, H x ≤ H' x) : R r - H r / (2 * r) ≤ R' r - H' r / (2 * r) := by
  simpa [m.eq, m'.eq] using integral_mono_on l (m.1 ..) (m'.1 ..) fun x i => by gcongr; exact h x i

theorem mono (m' : Mean H' R') (l : 0 ≤ r) (h : ∀ x ∈ Icc 0 r, H x ≤ H' x) : R r ≤ R' r := by
  linarith [m.sub_mono m' l h, div_le_div_of_nonneg_right (h r ⟨l, le_rfl⟩) (mul_nonneg two_pos.le l)]

theorem sub_le_div (p : 0 < a) (l : a ≤ r) (h : ∀ x ∈ Icc a r, H x ≤ c) : R r - R a ≤ (c - H a) / (2 * a) := by
  have d (x : ℝ) (i : a ≤ x) : HasDerivAt (fun x => -(c / (2 * x))) (c / (2 * x ^ 2)) x := by
    have := p.trans_le i
    refine ((hasDerivAt_const x c).div ((hasDerivAt_id' x).const_mul 2) (by positivity)).neg.congr_deriv ?_
    field_simp; ring
  have := integral_le_sub_of_hasDeriv_right_of_le l (fun x i => (d x i.1).continuousAt.continuousWithinAt) (fun x i => (d x i.1.le).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le l).1 (m.1 a r)) fun x i => by gcongr; exact h x (Ioo_subset_Icc_self i)
  rw [m.eq, m.eq, ← integral_add_adjacent_intervals (m.1 0 a) (m.1 a r), sub_div]
  linarith [div_le_div_of_nonneg_right (h r ⟨l, le_rfl⟩) (mul_nonneg two_pos.le (p.le.trans l))]

theorem sub_le (z : H 0 = 0) (n : 0 ≤ a) (l : a ≤ r) (h : ∀ x ∈ Icc a r, H x - H a ≤ s * (x ^ 2 - a ^ 2)) : R r - R a ≤ s * (r - a) := by
  obtain rfl | p := n.eq_or_lt
  · simpa [m.eq 0] using m.mono (sq.mul s) l fun x i => by simpa [z] using h x i
  have := (m.add (sq.mul (-s))).sub_le_div p l (c := H a + -s * a ^ 2) fun x i => by linarith [h x i]
  rw [sub_self, zero_div] at this
  linarith

theorem le_sub (z : H 0 = 0) (n : 0 ≤ a) (l : a ≤ r) (h : ∀ x ∈ Icc a r, s * (x ^ 2 - a ^ 2) ≤ H x - H a) : s * (r - a) ≤ R r - R a := by
  linarith [(m.mul (-1)).sub_le (s := -s) (by simp [z]) n l fun x i => by linarith [h x i]]

end Mean

open GaussianFoundations GaussianFoundations.Galois Maass in
theorem _root_.Maass.Sys.mean {Ω : Lin} [Tensor Ω] (X : Sys Ω) (k : SubField Ω) {κ : ℝ} (p : 0 < κ) :
    Mean (fun x => X.hull k (κ * x ^ 2) / κ) (X.rad k κ) := by
  refine ⟨fun a r => ?_, fun r => by simp only [Sys.rad, div_div, mul_left_comm κ 2, mul_assoc]⟩
  have n (x : ℝ) : 0 ≤ κ * x ^ 2 := by positivity
  have m : Monotone fun Λ => X.hull k (max 0 Λ) := fun _ _ l => Sys.hull_mono (le_max_left ..) (by gcongr)
  have : Measurable fun x : ℝ => X.hull k (κ * x ^ 2) := by
    convert m.measurable.comp (f := fun x : ℝ => κ * x ^ 2) (by fun_prop) using 1
    exact funext fun x => congrArg (X.hull k) (max_eq_right (n x)).symm
  refine (intervalIntegrable_const (c := exc ⊤ X.kernel / X.rank / 2)).mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
  have := X.rank_nonneg
  have := exc_nonneg ⊤ X.kernel
  have := X.hull_nonneg (k := k) (n x)
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), div_div]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ((div_le_div_of_nonneg_right (rawHull_le (n x) k.top) X.rank_nonneg).trans_eq ?_)
  rw [excess_eq_zero₂.2 le_top]; ring

end SteinbergRankThree.Radius
