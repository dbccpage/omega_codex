import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Dual
open Complex Set MeasureTheory Filter Topology
open scoped FourierTransform Real

def lap (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ y : ℝ, f y * exp (z * y)

variable {f : ℝ → ℂ} {ε η T B E : ℝ}

structure Inverts (f : ℝ → ℂ) (ε : ℝ) : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f
  integrable : Integrable fun t : ℝ => lap f (ε + t * I)

theorem Inverts.integral_laplace_mul_exp (h : Inverts f ε) (y : ℝ) : ∫ t : ℝ, lap f (ε + t * I) * exp (-(ε + t * I) * y) = 2 * π * f y := by
  let g (y : ℝ) : ℂ := f y * exp (ε * y)
  have c : Continuous g := h.continuous.mul (by fun_prop)
  have n : -(2 * π) ≠ 0 := by simp
  have e : 𝓕 g = fun t : ℝ => lap f (ε + (-(2 * π) * t : ℝ) * I) := funext fun t => by
    rw [Real.fourier_real_eq_integral_exp_smul, lap]
    congr 1 with y
    simp only [g, smul_eq_mul, mul_left_comm _ (f y), ← exp_add]; push_cast; ring_nf
  have := congrFun (c.fourierInv_fourier_eq (c.integrable_of_hasCompactSupport h.compact.mul_right)
    (e ▸ h.integrable.comp_mul_left' n)) y
  have s := Measure.integral_comp_mul_left (fun t : ℝ => lap f (ε + t * I) * exp (-(ε + t * I) * y)) (-(2 * π))
  rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos, eq_inv_smul_iff₀ Real.two_pi_pos.ne'] at s
  rw [← s, show f y = g y * exp (-(ε * y)) by simp [g, mul_assoc, ← exp_add], ← this, Real.fourierInv_eq', e,
    ← integral_mul_const, real_smul]
  push_cast
  congr 2 with t
  simp only [smul_eq_mul, mul_comm (exp _) (lap _ _), mul_assoc, ← exp_add, RCLike.inner_apply, conj_trivial]
  push_cast; ring_nf

def Pairs (f : ℝ → ℂ) (ε : ℝ) (G : ℂ → ℂ) (r : ℂ) : Prop :=
  Integrable (fun t : ℝ => lap f (ε + t * I) * G (ε + t * I)) ∧ ∫ t : ℝ, lap f (ε + t * I) * G (ε + t * I) = 2 * π * r

theorem Inverts.superpose (h : Inverts f ε) {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {c : X → ℂ}
    {d : X → ℝ} (hc : Measurable c) (hd : Measurable d) (i : Integrable (fun x => ‖c x‖ * Real.exp (-ε * d x)) μ) :
    Pairs f ε (fun z => ∫ x, c x * exp (-z * d x) ∂μ) (∫ x, c x * f (d x) ∂μ) := by
  have j : Integrable (fun q : ℝ × X => lap f (ε + q.1 * I) * (c q.2 * exp (-(ε + q.1 * I) * d q.2))) (volume.prod μ) :=
    (h.integrable.norm.mul_prod i).mono' (h.integrable.1.comp_fst.mul (Measurable.aestronglyMeasurable (by fun_prop)))
      (.of_forall fun q => by simp [norm_exp])
  simp only [Pairs, ← integral_const_mul]
  refine ⟨j.integral_prod_left, (integral_integral_swap j).trans ?_⟩
  simp only [mul_left_comm _ (c _), integral_const_mul, h.integral_laplace_mul_exp]

theorem Inverts.series (h : Inverts f ε) {ι : Type} [Countable ι] {c : ι → ℂ} {d : ι → ℝ}
    (s : Summable fun n => ‖c n‖ * Real.exp (-ε * d n)) :
    Pairs f ε (fun z => ∑' n, c n * exp (-z * d n)) (∑' n, c n * f (d n)) := by
  let _ : MeasurableSpace ι := ⊤
  have e (g : ι → ℂ) : ∫ n, g n ∂.count = ∑' n, g n := by
    by_cases i : Integrable g .count
    · simp [integral_countable i]
    · rw [integral_undef i, tsum_eq_zero_of_not_summable fun s => i (integrable_count_iff.2 s.norm)]
  simpa only [e] using h.superpose .count (c := c) (d := d) .of_discrete .of_discrete (integrable_count_iff.2 s.norm)

theorem Inverts.pole (h : Inverts f ε) (zero : ∀ y ≤ 0, f y = 0) {w : ℂ} (hw : w.re < ε) :
    Pairs f ε (fun z => (z - w)⁻¹) (lap f w) := by
  have := h.superpose (volume.restrict (Ioi 0)) (c := fun y : ℝ => exp (w * y)) (d := fun y => y) (by fun_prop) (by fun_prop)
    ((integrableOn_exp_mul_Ioi (sub_neg.2 hw) 0).congr (.of_forall fun y => by simp [norm_exp, ← Real.exp_add]; ring))
  have e (t : ℝ) : ∫ y : ℝ in Ioi 0, exp (w * y) * exp (-(ε + t * I) * y) = (ε + t * I - w)⁻¹ := by
    simp only [← exp_add, ← add_mul]
    rw [integral_exp_mul_complex_Ioi (by simpa), ← sub_eq_add_neg, ← neg_sub, neg_div_neg_eq]; simp
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun y : ℝ => exp (w * y) * f y) fun y hy => by
    simp [zero y (not_lt.1 hy)]] at this
  simp only [Pairs, e, mul_comm (exp _) (f _)] at this
  exact this

theorem shift_line {H : ℂ → ℂ} {g : ℝ → ℂ} (hε : ε ∈ Icc 0 1) (hη : η ∈ Icc 0 1) (hT : 0 < T) (i : Integrable g)
    (d : DifferentiableOn ℂ H (Icc (-η) ε ×ℂ Icc (-T) T)) (eq : ∀ t ∈ Icc (-T) T, g t = H (ε + t * I))
    (left : ∀ t ∈ Icc (-T) T, ‖H ((-η : ℝ) + t * I)‖ ≤ E / T)
    (ends : ∀ t : ℝ, |t| = T → ∀ x ∈ Icc (-η) ε, ‖H (x + t * I)‖ ≤ E)
    (far : ∀ t : ℝ, T ≤ |t| → ‖g t‖ ≤ E * (1 + t ^ 2)⁻¹) : ‖∫ t, g t‖ ≤ 10 * E := by
  have l : -η ≤ ε := by linarith [hε.1, hη.1]
  have l' : -T ≤ T := by linarith
  have E0 : 0 ≤ E := (norm_nonneg _).trans (ends T (abs_of_pos hT) ε ⟨l, le_rfl⟩)
  have r := integral_boundary_rect_eq_zero_of_differentiableOn H ⟨-η, -T⟩ ⟨ε, T⟩ (by simpa only [uIcc_of_le l, uIcc_of_le l'])
  have a (t : ℝ) (ht : |t| = T) : ‖∫ x : ℝ in -η..ε, H (x + t * I)‖ ≤ E * 2 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ends t ht x (uIcc_of_le l ▸ uIoc_subset_uIcc hx)).trans
      (by gcongr; grind)
  have b : ‖∫ t : ℝ in -T..T, H ((-η : ℝ) + t * I)‖ ≤ E * 2 :=
    (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => left t (uIcc_of_le l' ▸ uIoc_subset_uIcc ht)).trans_eq
      (by rw [abs_of_pos (by linarith)]; field_simp; ring)
  have m : ‖∫ t in Icc (-T) T, g t‖ ≤ 6 * E := by
    rw [setIntegral_congr_fun measurableSet_Icc eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le l']
    have := congrArg norm (eq_sub_of_add_eq' (sub_eq_zero.1 r))
    simp only [norm_smul, norm_I, one_mul] at this
    grw [this, norm_sub_le, norm_sub_le, norm_smul, norm_I, b, a T (abs_of_pos hT), a (-T) (by simp [hT.le])]
    linarith
  have j := integrable_inv_one_add_sq.const_mul E
  have o : ‖∫ t in (Icc (-T) T)ᶜ, g t‖ ≤ E * π := by
    rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
    exact (norm_integral_le_of_norm_le j.integrableOn (ae_restrict_of_forall_mem measurableSet_Icc.compl fun t ht =>
      far t (le_of_not_ge fun h => ht (abs_le.1 h)))).trans (setIntegral_le_integral j (.of_forall fun _ => by positivity))
  grw [← integral_add_compl (measurableSet_Icc (a := -T) (b := T)) i, norm_add_le, m, o, Real.pi_le_four]
  linarith

structure IsSmall (f : ℝ → ℂ) (η ε T E : ℝ) : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f
  zero : ∀ y ≤ 0, f y = 0
  entire : Differentiable ℂ (lap f)
  left (z : ℂ) : z.re = -η → ‖lap f z‖ ≤ E / T
  far (z : ℂ) : z.re ≤ ε → T ≤ |z.im| → ‖lap f z‖ ≤ E * (1 + z.im ^ 2)⁻¹

theorem IsSmall.inverts (h : IsSmall f η ε T E) : Inverts f ε := by
  refine ⟨h.1, h.2, (h.entire.continuous.comp' (by fun_prop)).locallyIntegrable.integrable_of_isBigO_cocompact
    (.of_bound E ?_) (integrable_inv_one_add_sq.integrableAtFilter _)⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop T] with t ht
  rw [Real.norm_of_nonneg (by positivity)]
  simpa using h.far (ε + t * I) (by simp) (by simpa using ht)

theorem IsSmall.nonneg (h : IsSmall f η ε T E) (hT : 0 < T) : 0 ≤ E := by
  simpa using (le_div_iff₀ hT).1 ((norm_nonneg _).trans (h.left (-η) (by simp)))

theorem IsSmall.explicit (h : IsSmall f η ε T E) (hε : ε ∈ Ioc 0 1) (hη : η ∈ Icc 0 1) (hT : 0 < T)
    {ι κ : Type} [Countable ι] {c : ι → ℂ} {d : ι → ℝ} (hc : ∀ s, ∑ n ∈ s, ‖c n‖ * Real.exp (-ε * d n) ≤ B)
    {Z : Finset κ} {m w : κ → ℂ} (hw : ∀ i ∈ Z, (w i).re ≤ 0) (hm : (∑ i ∈ Z, ‖m i‖) / ε ≤ B) {G : ℂ → ℂ}
    (hG : ∀ z ∈ Icc (-η) ε ×ℂ Icc (-T) T, DifferentiableAt ℂ G z ∧ ‖G z‖ ≤ B ∧
      (z.re = ε → G z = ∑' n, c n * exp (-z * d n) - ∑ i ∈ Z, m i / (z - w i))) :
    ‖∑' n, c n * f (d n) - ∑ i ∈ Z, m i * lap f (w i)‖ ≤ 4 * B * E := by
  have B0 : 0 ≤ B := by simpa using hc ∅
  have E0 := h.nonneg hT
  have s := summable_of_sum_le (fun _ => by positivity) hc
  have a := h.inverts.series s
  have b (i) (hi : i ∈ Z) := h.inverts.pole h.zero ((hw i hi).trans_lt hε.1)
  have p : Pairs f ε (fun z => ∑' n, c n * exp (-z * d n) - ∑ i ∈ Z, m i / (z - w i))
      (∑' n, c n * f (d n) - ∑ i ∈ Z, m i * lap f (w i)) := by
    simp only [Pairs, mul_sub, Finset.mul_sum, div_eq_mul_inv, mul_left_comm _ (m _)]
    have j (i) (hi : i ∈ Z) := (b i hi).1.const_mul (m i)
    refine ⟨a.1.sub (integrable_finsetSum _ j), ?_⟩
    rw [integral_sub a.1 (integrable_finsetSum _ j), a.2, integral_finsetSum _ j]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [integral_const_mul, (b i hi).2])
  have l : -η ≤ ε := by linarith [hε.1, hη.1]
  have G' {x t : ℝ} (hx : x ∈ Icc (-η) ε) (ht : t ∈ Icc (-T) T) := hG (x + t * I) ⟨by simpa using hx, by simpa using ht⟩
  have two : B ≤ 2 * B := by linarith
  have := shift_line (H := fun z => lap f z * G z) (E := 2 * B * E) (Ioc_subset_Icc_self hε) hη hT p.1
    (fun z hz => ((h.entire z).mul (hG z hz).1).differentiableWithinAt)
    (fun t ht => by rw [(G' ⟨l, le_rfl⟩ ht).2.2 (by simp)]) (fun t ht => ?_) (fun t ht x hx => ?_) fun t ht => ?_
  · rw [p.2, norm_mul, show ‖(2 * π : ℂ)‖ = 2 * π by simp] at this
    grw [← Real.pi_gt_three.le] at this
    linarith [mul_nonneg B0 E0]
  · exact (norm_mul_le_of_le (h.left _ (by simp)) ((G' ⟨le_rfl, l⟩ ht).2.1.trans two)).trans_eq (by ring)
  · refine (norm_mul_le_of_le (r₁ := E) ((h.far _ (by simpa using hx.2) (by simp [ht])).trans ?_)
      ((G' hx (abs_le.1 ht.le)).2.1.trans two)).trans_eq (by ring)
    exact mul_le_of_le_one_right E0 (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  · refine (norm_mul_le_of_le (h.far _ (by simp) (by simpa)) (norm_sub_le_of_le (r₁ := B) (r₂ := B) ?_ ?_)).trans_eq (by simp; ring)
    · exact (tsum_of_norm_bounded s.hasSum fun n => by simp [norm_exp]).trans (s.tsum_le_of_sum_le hc)
    · refine le_trans ?_ hm
      rw [Finset.sum_div]
      refine norm_sum_le_of_le _ fun i hi => ?_
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hε.1 (le_trans (by simpa using hw i hi) (re_le_norm _))

end AutomorphicGLn.Converse.Dual
