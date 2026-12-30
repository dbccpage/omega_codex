import Gln.GaussianModel.SteinbergForms.Automorphic.DirichletSeries

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Set LSeries Complex MeasureTheory
open scoped Real

abbrev dyadicHeightMeasure : Measure ℝ := volume.restrict (Ioc 1 2)

instance : IsProbabilityMeasure dyadicHeightMeasure := ⟨by norm_num⟩

theorem tendsto_integral_exp_mul_I_dyadicHeightMeasure (c : ℝ) : Tendsto (fun T : ℝ => ∫ u, exp ((c * T * u : ℝ) * I) ∂dyadicHeightMeasure) atTop (𝓝 (if c = 0 then 1 else 0)) := by
  split_ifs with h
  · simpa only [h, zero_mul, ofReal_zero, exp_zero, integral_const, probReal_univ, one_smul] using tendsto_const_nhds
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun T p => ?_) (tendsto_id.const_div_atTop ((1 + 1) / |c|))
  simp_rw [ofReal_mul _ (_ : ℝ), mul_right_comm _ _ I]
  rw [← intervalIntegral.integral_of_le one_le_two, integral_exp_mul_complex (by simp [h, p.ne'])]
  grw [norm_div, norm_sub_le]
  simp [norm_exp, abs_of_pos p, div_div]

theorem tendsto_coefficient {x : ℕ → ℂ} (h : LSeriesSummable x 2) {n : ℕ} (ne : n ≠ 0) :
    Tendsto (fun T : ℝ => ∫ u, LSeries x (2 + (T * u : ℝ) * I) * imaginaryPower (T * u) n ∂dyadicHeightMeasure) atTop (𝓝 (term x 2 n)) := by
  have := tendsto_tsum_of_dominated_convergence h.norm (fun k : ℕ => (tendsto_integral_exp_mul_I_dyadicHeightMeasure (Real.log n - Real.log k)).const_mul (term x 2 k))
    (.of_forall fun T k => by grw [norm_mul, norm_integral_le_integral_norm]; simp only [norm_exp_ofReal_mul_I, integral_const, probReal_univ, one_smul, mul_one, le_refl])
  convert this using 2 with T
  · simp_rw [← integral_const_mul]
    rw [integral_tsum_of_summable_integral_norm (fun _ => Continuous.integrableOn_Ioc (by fun_prop))
      (by simpa only [norm_mul, norm_exp_ofReal_mul_I, integral_const, probReal_univ, one_smul, mul_one] using h.norm)]
    congr 1; ext u
    rw [LSeries, ← sub_neg_eq_add, ← term_shift, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [term, ite_mul, zero_mul, div_mul_eq_mul_div, mul_assoc, imaginaryPower, ← exp_add, ofReal_mul, ofReal_sub]; ring_nf
  rw [tsum_eq_single n fun k o => ?_]; simp
  obtain rfl | p := k.eq_zero_or_pos; simp
  rw [ite_eq_right fun e => o (Nat.cast_injective (Real.log_injOn_pos (by simpa) (by simpa [Nat.pos_iff_ne_zero]) (sub_eq_zero.1 e).symm)), mul_zero]

def poisson (γ t : ℝ) : ℝ := (1 + (t - γ) ^ 2)⁻¹

@[fun_prop] theorem continuous_poisson (γ) : Continuous (poisson γ) := .fun_inv₀ (by fun_prop) fun _ => by positivity
theorem poisson_pos (γ t) : 0 < poisson γ t := by unfold poisson; positivity

theorem poisson_near (γ : ℝ) {T : ℝ} (p : 0 < T) : ∫ u, poisson γ (T * u) ∂dyadicHeightMeasure ≤ π / T := by
  refine (setIntegral_le_integral ((integrable_inv_one_add_sq.comp_sub_right γ).comp_mul_left' p.ne') (.of_forall fun _ => (poisson_pos ..).le)).trans_eq ?_
  rw [Measure.integral_comp_mul_left fun t => (1 + (t - γ) ^ 2)⁻¹, integral_sub_right_eq_self fun t : ℝ => (1 + t ^ 2)⁻¹]
  simp [abs_of_pos p, div_eq_inv_mul]

theorem poisson_far (γ : ℝ) {T : ℝ} (p : 0 < T) : ∫ u, poisson γ (T * u) ∂dyadicHeightMeasure ≤ 10 / (1 + |γ|) := by
  rw [le_div_iff₀' (by positivity), ← integral_const_mul]
  refine (setIntegral_mono_on (g := fun u => 2 + 2 * T * poisson γ (T * u)) (Continuous.integrableOn_Ioc (by fun_prop)) (Continuous.integrableOn_Ioc (by fun_prop))
    measurableSet_Ioc fun u m => ?_).trans ?_
  · have : |γ| ≤ |T * u - γ| + 2 * T := abs_le.2 (by constructor <;> nlinarith [m.1, m.2, le_abs_self (T * u - γ), neg_abs_le (T * u - γ)])
    rw [← sub_le_iff_le_add, ← sub_mul, poisson, mul_inv_le_iff₀ (by positivity), ← sq_abs]
    nlinarith [sq_nonneg (|T * u - γ| - 1), abs_nonneg (T * u - γ)]
  grw [integral_add (by simp) (Continuous.integrableOn_Ioc (by fun_prop)), integral_const_mul, poisson_near γ p, Real.pi_le_four, mul_assoc, mul_div_cancel₀ _ p.ne']
  norm_num

theorem eq_zero_of_sparse {x : ℕ → ℂ} (h : LSeriesSummable x 2) {m : ℂ → ℝ} (pos : ∀ ρ, 0 ≤ m ρ) (sum : Summable fun ρ => m ρ / (1 + |ρ.im|))
    (k : ∀ ε > 0, ∃ T, ∀ᵐ t : ℝ, T ≤ t → ‖LSeries x (2 + t * I)‖ ≤ ε + ∑' ρ, m ρ * poisson ρ.im t) {n : ℕ} (ne : n ≠ 0) : x n = 0 := by
  suffices ‖term x 2 n‖ ≤ 0 by simpa [ne] using norm_le_zero_iff.1 this
  refine le_of_forall_gt_imp_ge_of_dense fun ε p => ?_
  obtain ⟨T₀, k⟩ := k ε p
  have : Countable m.support := (sum.countable_support.mono fun ρ n => div_ne_zero n (by positivity)).to_subtype
  replace sum : Summable fun ρ : m.support => 10 * (m ρ / (1 + |ρ.1.im|)) := (sum.mul_left 10).subtype m.support
  have nonneg (ρ t) : 0 ≤ m ρ * poisson ρ.im t := mul_nonneg (pos _) (poisson_pos ..).le
  have far {T : ℝ} (p : 0 < T) (ρ : m.support) : ‖∫ u, m ρ * poisson ρ.1.im (T * u) ∂dyadicHeightMeasure‖ ≤ 10 * (m ρ / (1 + |ρ.1.im|)) := by
    have := pos ρ
    grw [Real.norm_of_nonneg (integral_nonneg fun _ => nonneg ..), integral_const_mul, poisson_far _ p, mul_div_left_comm]
  have lim := tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℝ)) sum (fun ρ => by
    simpa [integral_const_mul] using (squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => (poisson_pos ..).le)
      ((eventually_gt_atTop 0).mono fun _ => poisson_near ρ.1.im) (tendsto_id.const_div_atTop π)).const_mul (m ρ)) ((eventually_gt_atTop 0).mono fun _ => far)
  refine (le_of_tendsto_of_tendsto (tendsto_coefficient h ne).norm (lim.const_add ε) ?_).trans (by simp)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop T₀] with T q l
  have i (ρ : m.support) : Integrable (fun u => m ρ * poisson ρ.1.im (T * u)) dyadicHeightMeasure := Continuous.integrableOn_Ioc (by fun_prop)
  have z (ρ : m.support) : 0 ≤ ∫ u, m ρ * poisson ρ.1.im (T * u) ∂dyadicHeightMeasure := integral_nonneg fun _ => nonneg ..
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg p.le (tsum_nonneg z)), ofReal_norm, ENNReal.ofReal_add p.le (tsum_nonneg z),
    ENNReal.ofReal_tsum_of_nonneg z (sum.of_norm_bounded (far q)), tsum_congr fun ρ => ofReal_integral_eq_lintegral_ofReal (i ρ) (.of_forall fun _ => nonneg ..),
    ← lintegral_tsum fun ρ => (i ρ).aemeasurable.ennreal_ofReal, ← mul_one (ENNReal.ofReal ε), ← measure_univ (μ := dyadicHeightMeasure), ← lintegral_const,
    ← lintegral_add_left measurable_const]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ((Measure.quasiMeasurePreserving_smul volume q.ne').ae k)] with u o k
  rw [smul_eq_mul] at k
  grw [← ofReal_norm, norm_mul, norm_imaginaryPower, mul_one, k (by nlinarith [o.1]), ENNReal.ofReal_add_le,
    ← tsum_subtype_eq_of_support_subset (s := m.support) (f := fun ρ => m ρ * poisson ρ.im (T * u)) fun _ => left_ne_zero_of_mul, Real.ofReal_le_enorm (tsum _), enorm_tsum_le_tsum_enorm]
  simp only [Real.enorm_eq_ofReal (nonneg ..), le_refl]

end SteinbergForms.Analysis
