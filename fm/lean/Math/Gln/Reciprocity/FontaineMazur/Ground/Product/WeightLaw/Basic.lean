import Mathlib
import Gln.ForMathlib.ValuedLattice.RealFiltration.Map

noncomputable section

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
open scoped NNReal ENNReal RealInnerProductSpace

namespace RealFiltration

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] (x y : RealFiltration L)

private theorem tendsto_zero_of_mul_sq_le {f : ℝ → ℝ} {C : ℝ} (nonneg : ∀ r, 0 ≤ f r)
    (le : ∀ r ≥ 0, f r * r ^ 2 ≤ C) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero' (.of_forall nonneg)
    ((eventually_gt_atTop 0).mono fun r pos => (le_div_iff₀ (by positivity)).2 (le r pos.le))
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))

theorem tendsto_val_step_zero : Tendsto (fun a => val (x.step a)) atTop (𝓝 0) := by
  have := (tendsto_zero_of_mul_sq_le (fun _ => relVal_nonneg _ _) fun r h => relVal_mul_sq_le x 0 1 h).comp
    (tendsto_atTop_add_const_right _ (-1) tendsto_id)
  simpa [Function.comp_def, step_zero, relVal, val_bot, zero_lt_one.not_ge] using this

theorem tendsto_val_step_mass : Tendsto (fun a => val (x.step a)) atBot (𝓝 (mass L)) := by
  have := ((tendsto_zero_of_mul_sq_le (fun _ => relVal_nonneg _ _)
    fun r h => relVal_mul_sq_le 0 x (-r) h).comp tendsto_neg_atBot_atTop).const_sub (mass L)
  simpa [step_zero, relVal, val_top] using this

theorem exists_law : ∃ μ : Measure ℝ,
    μ univ = .ofReal (mass L) ∧ ∀ a, μ (Ici a) = .ofReal (val (x.step a)) := by
  let F : StieltjesFunction ℝ :=
    { toFun t := val (x.step (-t))
      mono' _ _ h := val_mono (x.antitone_step (neg_le_neg h))
      right_continuous' t := continuousWithinAt_Ioi_iff_Ici.1 <|
        (continuous_val.tendsto _).comp ((x.tendsto_step_nhdsLT (-t)).comp tendsto_neg_nhdsGT) }
  have bot : Tendsto F atBot (𝓝 0) := x.tendsto_val_step_zero.comp tendsto_neg_atBot_atTop
  have top : Tendsto F atTop (𝓝 (mass L)) := x.tendsto_val_step_mass.comp tendsto_neg_atTop_atBot
  refine ⟨F.measure.map Neg.neg, ?_, fun a => ?_⟩
  · rw [Measure.map_apply measurable_neg .univ, preimage_univ, F.measure_univ bot top, sub_zero]
  · rw [Measure.map_apply measurable_neg measurableSet_Ici, neg_preimage, neg_Ici, F.measure_Iic bot]
    simp [F]

def law : Measure ℝ := x.exists_law.choose

theorem law_univ : x.law univ = .ofReal (mass L) := x.exists_law.choose_spec.1

theorem law_Ici (a : ℝ) : x.law (Ici a) = .ofReal (val (x.step a)) := x.exists_law.choose_spec.2 a

instance : IsFiniteMeasure x.law := ⟨by simp [law_univ]⟩

theorem isProbabilityMeasure_law (h : mass L = 1) : IsProbabilityMeasure x.law := ⟨by simp [law_univ, h]⟩

theorem law_real_univ : x.law.real univ = mass L := by simp [Measure.real, law_univ, mass_nonneg]

theorem law_real_Ici (a : ℝ) : x.law.real (Ici a) = val (x.step a) := by
  simp [Measure.real, law_Ici, val_nonneg]

theorem law_real_Iio (a : ℝ) : x.law.real (Iio a) = mass L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, law_real_univ, law_real_Ici]

theorem law_real_Ico {a b : ℝ} (h : a ≤ b) : x.law.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, law_real_Ici, law_real_Ici]

theorem law_real_Ioi (a : ℝ) : x.law.real (Ioi a) = val (⨆ b ∈ Ioi a, x.step b) := by
  obtain ⟨u, anti, lt, lim⟩ := exists_seq_strictAnti_tendsto a
  have h := tendsto_measure_iUnion_atTop (μ := x.law) (s := fun n => Ici (u n)) anti.antitone.Ici
  rw [iUnion_Ici_eq_Ioi_of_lt_of_tendsto lt lim] at h
  refine tendsto_nhds_unique (((ENNReal.tendsto_toReal (by simp)).comp h).congr fun n => x.law_real_Ici (u n)) ?_
  exact (continuous_val.tendsto _).comp
    ((x.tendsto_step_nhdsGT a).comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall lt⟩))

theorem law_eq {μ : Measure ℝ} (h : ∀ a, μ (Ici a) = .ofReal (val (x.step a))) : x.law = μ :=
  Measure.ext_of_Ici _ _ fun a => by rw [h, law_Ici]

theorem law_eq_law_iff (y : RealFiltration L') : x.law = y.law ↔ ∀ a, val (x.step a) = val (y.step a) :=
  ⟨fun h a => by rw [← law_real_Ici, h, law_real_Ici], fun h => x.law_eq fun a => by rw [h, law_Ici]⟩

@[simp] theorem law_map (f : MetricLatticeHom L L') : (x.map f).law = x.law :=
  (law_eq_law_iff ..).2 fun _ => f.val_map _

theorem law_const (c : ℝ) : (const c : RealFiltration L).law = ENNReal.ofReal (mass L) • Measure.dirac c :=
  law_eq _ fun a => by by_cases h : a ≤ c <;> simp [step_const, h, val_top, val_bot]

theorem law_translate (c : ℝ) : (x.translate c).law = x.law.map (· + c) := law_eq _ fun a => by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici, preimage_add_const_Ici, law_Ici, step_translate]

theorem law_smul (c : ℝ≥0) : (c • x).law = x.law.map (fun a : ℝ => c * a) := by
  obtain rfl | ne := eq_or_ne c 0
  · simp [RealFiltration.zero_smul, ← const_zero, law_const, law_univ]
  refine law_eq _ fun a => ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici, preimage_const_mul_Ici₀ _ (by positivity), law_Ici,
    step_smul ne]

theorem continuousAt_step {a : ℝ} (h : x.law {a} = 0) : ContinuousAt x.step a := by
  have e : ⨆ b ∈ Ioi a, x.step b = x.step a :=
    eq_of_le_of_val_le (iSup₂_le fun _ h => x.antitone_step h.le) <| by
      rw [← law_real_Ioi, ← law_real_Ici, measureReal_congr (Ioi_ae_eq_Ici' h)]
  refine continuousAt_iff_continuous_left'_right'.2 ⟨x.tendsto_step_nhdsLT a, ?_⟩
  rw [ContinuousWithinAt, ← e]
  exact x.tendsto_step_nhdsGT a

theorem continuousAt_step_left {a : ℝ} (h : x.law {a} = 0) :
    ContinuousAt (fun y : RealFiltration L => y.step a) x := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨r, hr, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (Metric.tendsto_nhds.1 (x.continuousAt_step h) (ε / 4) (by positivity))
  have small : ∀ᶠ y in 𝓝 x, dist y x ^ 2 < ε / 4 * r ^ 2 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp; positivity)
  filter_upwards [small] with y hy
  have h₁ := lt_of_mul_lt_mul_right ((relVal_mul_sq_le y x (a - r) hr.le).trans_lt hy) (sq_nonneg r)
  have h₂ := lt_of_mul_lt_mul_right ((relVal_mul_sq_le x y a hr.le).trans_lt (dist_comm x y ▸ hy)) (sq_nonneg r)
  have h₃ := @near (a - r) (by simp [abs_of_pos hr])
  have h₄ := @near (a + r) (by simp [abs_of_pos hr])
  rw [sub_add_cancel] at h₁
  rw [dist_eq_relVal_add_relVal] at h₃ h₄ ⊢
  linarith [relVal_triangle (y.step a) (x.step (a - r)) (x.step a), relVal_nonneg (x.step a) (x.step (a - r)),
    relVal_triangle (x.step a) (x.step (a + r)) (y.step a), relVal_nonneg (x.step (a + r)) (x.step a)]

theorem integral_primitive_law {w : ℝ → ℝ} (hw : Continuous w)
    (h : Integrable fun a => w a * layerCakeIntegrand val x.step a) :
    Integrable (fun b => ∫ a in 0..b, w a) x.law ∧
      ∫ b, (∫ a in 0..b, w a) ∂x.law = ∫ a, w a * layerCakeIntegrand val x.step a := by
  let k (a b : ℝ) : ℝ := w a * ((if a ≤ b then 1 else 0) - if a ≤ 0 then 1 else 0)
  have column (b) : ∫ a, k a b = ∫ a in 0..b, w a := by
    have int (p q) := (hw.integrableOn_Ioc (μ := volume) (a := p) (b := q)).integrable_indicator measurableSet_Ioc
    rw [intervalIntegral, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_sub (int ..) (int ..)]
    congr 1 with a
    simp only [k, Set.indicator, mem_Ioc]; grind
  have row (a) : Integrable (k a) x.law ∧ ∫ b, k a b ∂x.law = w a * layerCakeIntegrand val x.step a ∧
      ∫ b, ‖k a b‖ ∂x.law = ‖w a * layerCakeIntegrand val x.step a‖ := by
    obtain ⟨s, c, hs, e, e'⟩ : ∃ s c, MeasurableSet s ∧ k a = s.indicator (fun _ => c) ∧
        w a * layerCakeIntegrand val x.step a = x.law.real s * c := by
      by_cases ha : a ≤ 0
      · refine ⟨Iio a, -w a, measurableSet_Iio, ?_, ?_⟩
        · ext b; simp only [k, Set.indicator, mem_Iio]; grind
        · simp only [layerCakeIntegrand, if_pos ha, law_real_Iio, val_top]; ring
      · refine ⟨Ici a, w a, measurableSet_Ici, ?_, ?_⟩
        · ext b; simp only [k, Set.indicator, mem_Ici]; grind
        · simp only [layerCakeIntegrand, if_neg ha, law_real_Ici, val_bot]; ring
    rw [e, e']
    refine ⟨(integrable_const c).indicator hs, integral_indicator_const c hs, ?_⟩
    simp only [norm_indicator_eq_indicator_norm, integral_indicator_const _ hs]
    simp [abs_of_nonneg measureReal_nonneg]
  have meas : Measurable (Function.uncurry k) := (hw.measurable.comp measurable_fst).mul
    ((measurable_const.ite (measurableSet_le measurable_fst measurable_snd) measurable_const).sub
      (measurable_const.ite (measurableSet_le measurable_fst measurable_const) measurable_const))
  have int : Integrable (Function.uncurry k) (volume.prod x.law) :=
    (integrable_prod_iff meas.aestronglyMeasurable).2
      ⟨.of_forall fun a => (row a).1, h.norm.congr (.of_forall fun a => (row a).2.2.symm)⟩
  simp only [← column, ← (row _).2.1]
  exact ⟨int.integral_prod_right, (integral_integral_swap int).symm⟩

theorem memLp_law : MemLp (fun a => a) 2 x.law := (memLp_two_iff_integrable_sq (by fun_prop)).2 <| by
  simpa using (x.integral_primitive_law continuous_id' x.integrable_mul).1.mul_const 2

theorem integral_law : ∫ a, a ∂x.law = x.mean := by
  simpa [mean, lovasz] using
    (x.integral_primitive_law continuous_const (x.integrable_layerCakeIntegrand_val.const_mul 1)).2

theorem integral_sq_law : ∫ a, a ^ 2 ∂x.law = ‖x‖ ^ 2 := by
  rw [norm_def, dist_zero_sq_eq_integral, ← (x.integral_primitive_law continuous_id' x.integrable_mul).2,
    ← integral_const_mul]
  congr 1 with a
  rw [integral_id]; ring

theorem lintegral_exp_eq_lintegral_measure_Ici (μ : Measure ℝ) [SFinite μ] :
    ∫⁻ a, .ofReal (Real.exp a) ∂μ = ∫⁻ a, .ofReal (Real.exp a) * μ (Ici a) := by
  have e (b : ℝ) : ENNReal.ofReal (Real.exp b) = ∫⁻ a, (Iic b).indicator (fun a => .ofReal (Real.exp a)) a := by
    rw [lintegral_indicator measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic b) (.of_forall Real.exp_nonneg), integral_exp_Iic]
  rw [lintegral_congr e, lintegral_lintegral_swap]
  · exact lintegral_congr fun a => lintegral_indicator_const (measurableSet_Ici (a := a)) _
  · exact (Measurable.indicator (f := fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp p.2)) (by fun_prop)
      (measurableSet_le measurable_snd measurable_fst)).aemeasurable

theorem lintegral_exp_law :
    ∫⁻ a, .ofReal (Real.exp a) ∂x.law = ∫⁻ a, .ofReal (Real.exp a * val (x.step a)) := by
  simp only [lintegral_exp_eq_lintegral_measure_Ici, law_Ici, ENNReal.ofReal_mul (Real.exp_nonneg _)]

end RealFiltration
