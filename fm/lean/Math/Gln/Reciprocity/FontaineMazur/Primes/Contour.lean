import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions.Plateau

noncomputable section

open Complex MeasureTheory Set Filter Topology FontaineMazurTheory.Weil
open scoped Real FourierTransform

namespace FontaineMazurTheory.Primes

theorem integral_vertical_eq {f : ℂ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f (re ⁻¹' Icc a b))
    (bound : ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ C * (1 + z.im ^ 2)⁻¹) :
    ∫ t : ℝ, f (a + t * I) = ∫ t : ℝ, f (b + t * I) := by
  have bound' {x : ℝ} (hx : x ∈ Icc a b) (t : ℝ) : ‖f (x + t * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    simpa using bound (x + t * I) (by simpa using hx)
  have vertical {x : ℝ} (hx : x ∈ Icc a b) :
      Tendsto (fun T : ℝ => ∫ t in -T..T, f (x + t * I)) atTop (𝓝 (∫ t : ℝ, f (x + t * I))) := by
    refine intervalIntegral_tendsto_integral ?_ tendsto_neg_atTop_atBot tendsto_id
    refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (.of_forall (bound' hx))
    exact (hf.continuousOn.comp_continuous (by fun_prop) fun t => by simpa using hx).aestronglyMeasurable
  have horizontal (s : ℝ → ℝ) (hs : ∀ T, s T ^ 2 = T ^ 2) :
      Tendsto (fun T : ℝ => ∫ x in a..b, f (x + s T * I)) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => C * (1 + T ^ 2)⁻¹ * |b - a|) atTop (𝓝 0) := by
      simpa using ((tendsto_atTop_add_const_left _ (1 : ℝ)
        (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop.const_mul C).mul_const |b - a|
    refine squeeze_zero_norm (fun T => ?_) this
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab] at hx
    exact hs T ▸ bound' (Ioc_subset_Icc_self hx) _
  have limit := (((horizontal (fun T => -T) (by simp)).sub (horizontal (fun T => T) (by simp))).add
    ((vertical ⟨hab, le_rfl⟩).const_smul I)).sub ((vertical ⟨le_rfl, hab⟩).const_smul I)
  have zero (T : ℝ) := integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a, -T⟩ ⟨b, T⟩
    (hf.mono fun z hz => by simpa [uIcc_of_le hab] using hz.1)
  have := tendsto_nhds_unique (limit.congr zero) tendsto_const_nhds
  exact Eq.symm (by simpa [sub_eq_zero] using this)

variable {φ : ℝ → ℝ} {c : ℝ}

theorem integrable_test_mul_cexp (hφ : IsTest φ) (z : ℂ) :
    Integrable fun u : ℝ => φ u * exp (z * u) := by
  have := hφ.continuous
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (hφ.hasCompactSupport.comp_left ofReal_zero).mul_right

theorem integrable_abs_test_mul (hφ : IsTest φ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable fun u : ℝ => |φ u| * g u :=
  (hφ.continuous.abs.mul hg).integrable_of_hasCompactSupport hφ.hasCompactSupport.abs.mul_right

theorem differentiable_transform_test (hφ : IsTest φ) : Differentiable ℂ (transform φ) := by
  intro z
  have := hφ.continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun (w : ℂ) (u : ℝ) => φ u * (exp (w * u) * u))
    (bound := fun u => |φ u| * (Real.exp ((‖z‖ + 1) * |u|) * |u|))
    (Metric.closedBall_mem_nhds z one_pos) (.of_forall fun w => (integrable_test_mul_cexp hφ w).1)
    (integrable_test_mul_cexp hφ z) (by fun_prop) (.of_forall fun u w hw => ?_)
    (integrable_abs_test_mul hφ (by fun_prop))
    (.of_forall fun u w _ => (hasDerivAt_mul_const _).cexp.const_mul _)).2.differentiableAt
  simp only [norm_mul, norm_real, Real.norm_eq_abs]
  grw [norm_exp_le_exp_norm, norm_mul, norm_le_of_mem_closedBall hw, norm_real, Real.norm_eq_abs]

theorem norm_transform_test_le (hφ : IsTest φ) {z : ℂ} (hz : z.re ∈ Icc (-(2 / 5)) (2 / 5))
    {g : ℝ → ℝ} (hg : Continuous g) (le : ∀ u, Real.exp (z.re * u) ≤ g u) :
    ‖transform φ z‖ ≤ 4 * (∫ u, (|φ u| + |iteratedDeriv 6 φ u|) * g u) / (1 + z.im ^ 2) ^ 3 := by
  have eq (k : ℕ) : ‖transform (iteratedDeriv k φ) z‖ = ‖z‖ ^ k * ‖transform φ z‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, (hφ.iteratedDeriv k).isSmooth.transform_deriv
        ⟨by linarith [hz.1], by linarith [hz.2]⟩, norm_mul, ih, norm_neg]
      ring
  have bound {ψ : ℝ → ℝ} (hψ : IsTest ψ) : ‖transform ψ z‖ ≤ ∫ u, |ψ u| * g u :=
    norm_integral_le_of_norm_le (integrable_abs_test_mul hψ hg) (.of_forall fun u => by
      simpa [norm_exp] using mul_le_mul_of_nonneg_left (le u) (abs_nonneg (ψ u)))
  have cube : (1 + z.im ^ 2) ^ 3 ≤ 4 * (1 + ‖z‖ ^ 6) := by
    grw [← sq_abs z.im, abs_im_le_norm]
    nlinarith [mul_nonneg (sq_nonneg (1 - ‖z‖ ^ 2)) (by positivity : 0 ≤ 1 + ‖z‖ ^ 2)]
  simp only [add_mul]
  rw [integral_add (integrable_abs_test_mul hφ hg) (integrable_abs_test_mul (hφ.iteratedDeriv 6) hg),
    le_div_iff₀ (by positivity)]
  grw [cube, ← bound hφ, ← bound (hφ.iteratedDeriv 6), eq]
  linarith

theorem integrable_transform_test (hφ : IsTest φ) (hc : c ∈ Icc (-(2 / 5)) (2 / 5)) :
    Integrable fun t : ℝ => transform φ (c + t * I) := by
  have := (differentiable_transform_test hφ).continuous
  refine (integrable_inv_one_add_sq.const_mul
    (4 * ∫ u, (|φ u| + |iteratedDeriv 6 φ u|) * Real.exp (c * u))).mono' (by fun_prop)
    (.of_forall fun t => ?_)
  refine (norm_transform_test_le hφ (by simpa using hc) (g := fun u => Real.exp (c * u))
    (by fun_prop) (by simp)).trans ?_
  rw [show (c + t * I).im = t by simp, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_self_pow₀ (by nlinarith) three_ne_zero)

theorem integral_transform_test_mul_exp (hφ : IsTest φ) (hc : c ∈ Icc (-(2 / 5)) (2 / 5)) (x : ℝ) :
    ∫ t : ℝ, transform φ (c + t * I) * exp (-((c + t * I) * x)) = 2 * π * φ x := by
  have := hφ.continuous
  have eq : 𝓕 (fun u : ℝ => φ u * exp (c * u)) = fun ξ : ℝ => transform φ (c + (-2 * π * ξ : ℝ) * I) := by
    ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, transform]
    congr with u
    rw [smul_eq_mul, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  have inversion := (integrable_test_mul_cexp hφ c).fourierInv_fourier_eq (v := x)
    (eq ▸ (integrable_transform_test hφ hc).comp_mul_left' (by simp)) (by fun_prop)
  set H := fun t : ℝ => transform φ (c + t * I) * exp (-((c + t * I) * x))
  have key : ∫ ξ, H (-2 * π * ξ) = φ x := by
    refine mul_right_cancel₀ (exp_ne_zero (c * x)) ?_
    rw [← inversion, eq, Real.fourierInv_eq', ← integral_mul_const]
    congr with ξ
    simp only [H, smul_eq_mul]
    rw [mul_assoc, ← exp_add, mul_comm]
    congr 2
    simp
    ring
  rw [← key, Measure.integral_comp_mul_left, abs_inv, neg_mul, abs_neg, abs_of_pos (by positivity),
    real_smul]
  have : (π : ℂ) ≠ 0 := by simp
  push_cast
  field

theorem integral_transform_test_mul_integral (hφ : IsTest φ) (hc : c ∈ Icc (-(2 / 5)) (2 / 5))
    {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {w : X → ℂ} {ℓ : X → ℝ}
    (hw : Measurable w) (hℓ : Measurable ℓ) (int : Integrable (fun x => w x * exp (-(c * ℓ x))) μ) :
    letI H (t : ℝ) := transform φ (c + t * I) * ∫ x, w x * exp (-((c + t * I) * ℓ x)) ∂μ
    Integrable H ∧ ∫ t, H t = 2 * π * ∫ x, w x * φ (ℓ x) ∂μ := by
  have := (differentiable_transform_test hφ).continuous.measurable
  have both : Integrable (Function.uncurry fun (t : ℝ) x =>
      transform φ (c + t * I) * (w x * exp (-((c + t * I) * ℓ x)))) (volume.prod μ) :=
    ((integrable_transform_test hφ hc).mul_prod int).mono
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ⟨t, x⟩ => by simp [norm_exp])
  simp only [← integral_const_mul]
  refine ⟨both.integral_prod_left, ?_⟩
  rw [integral_integral_swap both]
  congr with x
  simp only [mul_left_comm _ (w x), integral_const_mul, integral_transform_test_mul_exp hφ hc]

structure Continues (b : ℕ → ℂ) (δ : ℂ) : Prop where
  summable : LSeriesSummable b (7 / 5)
  exists_eq : ∃ (G : ℂ → ℂ) (A : ℝ), 0 < A ∧ DifferentiableOn ℂ G (re ⁻¹' Icc (3 / 5) (7 / 5)) ∧
    (∀ s : ℂ, s.re ∈ Icc (3 / 5) (7 / 5) → ‖G s‖ ≤ A * (1 + s.im ^ 2) ^ 2) ∧
    ∀ s : ℂ, s.re = 7 / 5 → G s = LSeries b s - δ / (s - 1)

theorem integral_count_nat (f : ℕ → ℂ) : ∫ n, f n ∂.count = ∑' n, f n := by
  by_cases h : Integrable f .count
  · simpa using integral_countable h
  · rw [integral_undef h, tsum_eq_zero_of_not_summable fun hs => h (integrable_count_iff.2 hs.norm)]

theorem Continues.norm_tsum_sub_le {b : ℕ → ℂ} {δ : ℂ} (h : Continues b δ) :
    ∃ K > 0, ∀ φ, IsTest φ → (∀ v ≤ 0, φ v = 0) →
      ‖∑' n : ℕ, b n / n * φ (Real.log n) - δ * deg φ‖ ≤
        K * ∫ v, (|φ v| + |iteratedDeriv 6 φ v|) * Real.exp (-(2 / 5) * v) := by
  obtain ⟨G, A, hA, hG, growth, eq⟩ := h.exists_eq
  refine ⟨2 * A, by positivity, fun φ hφ zero => ?_⟩
  have hc : (2 / 5 : ℝ) ∈ Icc (-(2 / 5)) (2 / 5) := by norm_num
  have term (z : ℂ) (n : ℕ) : b n / n * exp (-(z * Real.log n)) = LSeries.term b (1 + z) n := by
    obtain rfl | hn := eq_or_ne n 0
    · simp
    have ne : (n : ℂ) ≠ 0 := mod_cast hn
    rw [LSeries.term_of_ne_zero hn, cpow_add _ _ ne, cpow_one, cpow_def_of_ne_zero ne, exp_neg,
      natCast_log, mul_comm z]
    ring
  obtain ⟨int₁, eq₁⟩ := integral_transform_test_mul_integral hφ hc (μ := .count)
    (w := fun n : ℕ => b n / n) (ℓ := fun n => Real.log n) .of_discrete .of_discrete (by
      simp only [term, integrable_count_iff]
      rw [show 1 + ((2 / 5 : ℝ) : ℂ) = 7 / 5 by push_cast; ring]
      exact Summable.norm h.summable)
  obtain ⟨int₂, eq₂⟩ := integral_transform_test_mul_integral hφ hc (μ := volume.restrict (Ioi 0))
    (w := fun _ : ℝ => δ) (ℓ := fun x => x) measurable_const measurable_id (by
      simp only [← neg_mul]
      exact (integrableOn_exp_mul_complex_Ioi (by simp) 0).const_mul δ)
  have right : ∫ t : ℝ, transform φ ((2 / 5 : ℝ) + t * I) * G (1 + ((2 / 5 : ℝ) + t * I)) =
      2 * π * (∑' n : ℕ, b n / n * φ (Real.log n) - δ * deg φ) := by
    have mass : ∫ x in Ioi 0, δ * φ x = δ * deg φ := by
      rw [integral_const_mul, integral_complex_ofReal,
        setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun x hx => zero x (not_lt.1 hx),
        deg]
    rw [mul_sub, ← mass, ← integral_count_nat, ← eq₁, ← eq₂, ← integral_sub int₁ int₂]
    congr with t
    rw [← mul_sub, eq _ (by norm_num), integral_count_nat, integral_const_mul]
    simp only [term]
    simp only [← neg_mul]
    rw [integral_exp_mul_complex_Ioi (by simp), neg_div_neg_eq]
    simp [LSeries, div_eq_mul_inv]
  have mem {z : ℂ} (hz : z.re ∈ Icc (-(2 / 5)) (2 / 5)) : (1 + z).re ∈ Icc (3 / 5) (7 / 5) := by
    rw [add_re, one_re]
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have decay {z : ℂ} (hz : z.re ∈ Icc (-(2 / 5)) (2 / 5)) (g : ℝ → ℝ) (hg : Continuous g)
      (le : ∀ u, Real.exp (z.re * u) ≤ g u) : ‖transform φ z * G (1 + z)‖ ≤
        4 * A * (∫ u, (|φ u| + |iteratedDeriv 6 φ u|) * g u) * (1 + z.im ^ 2)⁻¹ := by
    grw [norm_mul, growth _ (mem hz), norm_transform_test_le hφ hz hg le, add_im, one_im, zero_add]
    exact le_of_eq (by field)
  have shift := integral_vertical_eq (f := fun z => transform φ z * G (1 + z)) hc.1
    ((differentiable_transform_test hφ).differentiableOn.mul (hG.comp (by fun_prop) fun _ => mem))
    fun z hz => decay hz (fun u => Real.exp (2 / 5 * |u|)) (by fun_prop) fun u => by
      grw [le_abs_self (z.re * u), abs_mul, abs_le.2 hz]
  set N := ∫ v, (|φ v| + |iteratedDeriv 6 φ v|) * Real.exp (-(2 / 5) * v)
  have left : ‖2 * π * (∑' n : ℕ, b n / n * φ (Real.log n) - δ * deg φ)‖ ≤
      ∫ t : ℝ, 4 * A * N * (1 + t ^ 2)⁻¹ := by
    rw [← right, ← shift]
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _) (.of_forall fun t => ?_)
    refine (decay (by norm_num) (fun v => Real.exp (-(2 / 5) * v)) (by fun_prop) (by simp)).trans ?_
    simp [N]
  rw [integral_const_mul, integral_univ_inv_one_add_sq, norm_mul,
    show ‖2 * (π : ℂ)‖ = 2 * π by simp [Real.pi_nonneg]] at left
  nlinarith [Real.pi_pos]

end FontaineMazurTheory.Primes
