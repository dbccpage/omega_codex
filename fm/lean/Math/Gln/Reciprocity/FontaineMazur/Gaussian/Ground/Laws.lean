import Mathlib

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace FontaineMazurTheory.Gaussian

variable {μ ρ : Measure ℝ} {v : ℝ≥0}

theorem tendsto_inv_sqrt_succ : Tendsto (fun n : ℕ => (√(n + 1))⁻¹) atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).inv_tendsto_atTop

theorem tendsto_charFun_pow [IsProbabilityMeasure μ] (sq : Integrable (· ^ 2) μ) (mean : ∫ a, a ∂μ = 0)
    (var : ∫ a, a ^ 2 ∂μ = v) (t : ℝ) :
    Tendsto (fun n : ℕ => charFun μ ((√n)⁻¹ * t) ^ n) atTop (𝓝 (charFun (gaussianReal 0 v) t)) := by
  obtain rfl | pos := eq_zero_or_pos v
  · have zero := (integral_eq_zero_iff_of_nonneg (fun a => sq_nonneg a) sq).1 var
    have one (s) : charFun μ s = 1 := by
      rw [charFun_apply_real, integral_congr_ae (g := fun _ => 1) (zero.mono fun a h => by simp_all)]
      simp
    simp [one]
  have pos' : 0 < √(v : ℝ) := Real.sqrt_pos.2 pos
  have key := tendsto_charFun_inv_sqrt_mul_pow (P := μ) (X := fun a => (√v)⁻¹ * a) (by fun_prop)
    (by rw [integral_const_mul, mean, mul_zero])
    (by simp [mul_pow, integral_const_mul, var, pos.ne']) (√v * t)
  simp only [charFun_map_mul] at key
  convert key using 3 with n
  · congr 1; field_simp
  · rw [charFun_gaussianReal, ← Complex.ofReal_pow (_ * _), mul_pow, Real.sq_sqrt v.coe_nonneg]
    congr 1; push_cast; ring

theorem tendsto_gaussian [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (sq : Integrable (· ^ 2) μ)
    (mean : ∫ a, a ∂μ = 0) (var : ∫ a, a ^ 2 ∂μ = v) {ν : ℕ → ProbabilityMeasure ℝ}
    (eq : ∀ n t, charFun (ν n : Measure ℝ) t = charFun μ ((√(n + 1))⁻¹ * t) ^ n * charFun ρ ((√(n + 1))⁻¹ * t)) :
    Tendsto ν atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Tendsto (fun n : ℕ => charFun ρ ((√(n + 1))⁻¹ * t)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      ((continuous_charFun (μ := ρ)).tendsto _).comp (tendsto_inv_sqrt_succ.mul_const t)
  have key := (((tendsto_charFun_pow sq mean var t).comp (tendsto_add_atTop_nat 1)).div (one μ)
    one_ne_zero).mul (one ρ)
  rw [div_one, mul_one] at key
  refine key.congr' (((one μ).eventually_ne one_ne_zero).mono fun n ne => ?_)
  simp [eq, pow_succ, ne]

def beyond (R a : ℝ) : ℝ := max (|a| - R) 0 ^ 2

theorem beyond_le {R : ℝ} (h : 0 ≤ R) (a : ℝ) : beyond R a ≤ a ^ 2 - min (a ^ 2) (R ^ 2) := by
  rw [beyond, ← sq_abs a]
  obtain le | le := le_total |a| R
  · simp [le]
  · rw [max_eq_left (by linarith)]; nlinarith [min_le_right (|a| ^ 2) (R ^ 2)]

theorem eventually_integral_beyond_le {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure ℝ}
    {ν' : ProbabilityMeasure ℝ} (lim : Tendsto ν l (𝓝 ν')) (sq : ∀ i, Integrable (· ^ 2) (ν i : Measure ℝ))
    (sq' : Integrable (· ^ 2) (ν' : Measure ℝ))
    (var : Tendsto (fun i => ∫ a, a ^ 2 ∂(ν i : Measure ℝ)) l (𝓝 (∫ a, a ^ 2 ∂(ν' : Measure ℝ))))
    {ε : ℝ} (pos : 0 < ε) : ∃ R : ℝ≥0, ∀ᶠ i in l, ∫ a, beyond R a ∂(ν i : Measure ℝ) ≤ ε := by
  have nonneg (R a : ℝ) : 0 ≤ min (a ^ 2) (R ^ 2) := by positivity
  have up : Tendsto (fun R : ℝ => ∫ a, min (a ^ 2) (R ^ 2) ∂(ν' : Measure ℝ)) atTop
      (𝓝 (∫ a, a ^ 2 ∂(ν' : Measure ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => by fun_prop)
      (.of_forall fun R => .of_forall fun a => ?_) sq' (.of_forall fun a => ?_)
    · rw [Real.norm_of_nonneg (nonneg ..)]; exact min_le_left ..
    · exact tendsto_const_nhds.congr' (((tendsto_pow_atTop two_ne_zero).eventually_ge_atTop (a ^ 2)).mono
        fun _ h => (min_eq_left h).symm)
  obtain ⟨R, hR, near⟩ := ((eventually_ge_atTop 0).and (up.eventually_const_lt (sub_lt_self _ pos))).exists
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun a => min (a ^ 2) (R ^ 2)) (by fun_prop) (R ^ 2) fun a => by
    rw [Real.norm_of_nonneg (nonneg ..)]; exact min_le_right ..
  refine ⟨⟨R, hR⟩, ?_⟩
  filter_upwards [(var.sub (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 lim f)).eventually_le_const
    (sub_lt_comm.1 near)] with i le
  rw [← integral_sub (sq i) (f.integrable _)] at le
  exact (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((sq i).sub (f.integrable _))
    (.of_forall (beyond_le hR))).trans le

theorem integrable_sq_gaussian (v : ℝ≥0) : Integrable (· ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem integral_sq_gaussian (v : ℝ≥0) : ∫ a, a ^ 2 ∂gaussianReal 0 v = v := by
  have := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rwa [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this

theorem continuous_gaussian :
    Continuous (Y := ProbabilityMeasure ℝ) fun v => ⟨gaussianReal 0 v, inferInstance⟩ := by
  refine continuous_iff_seqContinuous.2 fun v w h => ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
  have : Continuous fun v => charFun (gaussianReal 0 v) t := by
    simp only [charFun_gaussianReal]; fun_prop
  exact (this.tendsto w).comp h

theorem tendsto_measureReal_Ico {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure ℝ}
    (lim : Tendsto ν l (𝓝 ⟨gaussianReal 0 v, inferInstance⟩)) (ne : v ≠ 0) {a b : ℝ} (lt : a < b) :
    Tendsto (fun i => (ν i : Measure ℝ).real (Ico a b)) l (𝓝 ((gaussianReal 0 v).real (Ico a b))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp <|
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' lim <|
      gaussianReal_absolutelyContinuous 0 ne (by rw [frontier_Ico lt]; exact (toFinite _).measure_zero _)

theorem eventually_gaussian_Ico_le (ne : v ≠ 0) {t c : ℝ} (lt : gaussianPDFReal 0 v t < c) :
    ∀ᶠ r in 𝓝[>] 0, (gaussianReal 0 v).real (Ico t (t + r)) ≤ c * r := by
  have cont : Continuous (gaussianPDFReal 0 v) := by unfold gaussianPDFReal; fun_prop
  obtain ⟨δ, pos, near⟩ := Metric.eventually_nhds_iff.1 ((cont.tendsto t).eventually_le_const lt)
  filter_upwards [Ioo_mem_nhdsGT pos] with r hr
  rw [measureReal_def, gaussianReal_apply_eq_integral _ ne,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc _ ≤ ∫ _ in Ico t (t + r), c := setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        (by simp) measurableSet_Ico fun a ha => near (by rw [Real.dist_eq]; grind)
    _ = _ := by simp [hr.1.le, mul_comm]

end FontaineMazurTheory.Gaussian
