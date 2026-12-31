import Gln.Reciprocity.FontaineMazur.WeilPairing.SmoothFunctions

noncomputable section

open MeasureTheory Real Set Filter Topology
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

namespace FontaineMazurTheory.Automorphy.Completion

def primeMeasure : Measure ℝ := .sum fun n : ℕ => ENNReal.ofReal (vonMangoldt n) • .dirac (log n)

def archDensity (u : ℝ) : ℝ := (1 - exp (-2 * u))⁻¹

def archMeasure : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun u => .ofReal (archDensity u)

def placeMeasure : Measure ℝ := primeMeasure + archMeasure

def weilMeasure : Measure ℝ := placeMeasure + (placeMeasure.withDensity fun u => .ofReal (exp (-u))).map (-·)

def peak (σ u : ℝ) : ℝ := exp (-σ * max u 0 + min u 0)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → X} {P : ℝ → Prop} {u σ : ℝ}

instance : SFinite primeMeasure := by unfold primeMeasure; infer_instance
instance : SFinite archMeasure := by unfold archMeasure; infer_instance
instance : SFinite placeMeasure := by unfold placeMeasure; infer_instance

theorem integral_withDensity_ofReal {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Measurable w) (h0 : ∀ᵐ u ∂μ, 0 ≤ w u) (f : ℝ → X) :
    ∫ u, f u ∂μ.withDensity (fun u => .ofReal (w u)) = ∫ u, w u • f u ∂μ :=
  (integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal (by simp) f).trans
    (integral_congr_ae (h0.mono fun u h => by simp [h]))

theorem integrable_withDensity_ofReal {μ : Measure ℝ} {w : ℝ → ℝ} (hw : Measurable w) (h0 : ∀ᵐ u ∂μ, 0 ≤ w u) :
    Integrable f (μ.withDensity fun u => .ofReal (w u)) ↔ Integrable (fun u => w u • f u) μ :=
  (integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal (by simp)).trans
    (integrable_congr (h0.mono fun u h => by simp [h]))

@[fun_prop] theorem measurable_archDensity : Measurable archDensity := by unfold archDensity; fun_prop

theorem archDensity_pos (hu : 0 < u) : 0 < archDensity u := by simpa [archDensity] using hu

theorem archDensity_le (hu : 0 < u) : archDensity u ≤ 1 + u⁻¹ := by
  have h : exp (-2 * u) ≤ (1 + u)⁻¹ := by
    rw [neg_mul, exp_neg]; gcongr; linarith [add_one_le_exp (2 * u)]
  refine inv_le_of_inv_le₀ (by positivity) ?_
  rw [show (1 + u⁻¹)⁻¹ = 1 - (1 + u)⁻¹ by field_simp; ring]
  linarith

private theorem ae_density : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ archDensity u :=
  ae_restrict_of_forall_mem measurableSet_Ioi fun _ h => (archDensity_pos h).le

theorem integral_archMeasure (f : ℝ → X) : ∫ u, f u ∂archMeasure = ∫ u in Ioi 0, archDensity u • f u :=
  integral_withDensity_ofReal measurable_archDensity ae_density f

theorem integrable_archMeasure_iff : Integrable f archMeasure ↔ IntegrableOn (fun u => archDensity u • f u) (Ioi 0) :=
  integrable_withDensity_ofReal measurable_archDensity ae_density

theorem ae_archMeasure_iff : (∀ᵐ u ∂archMeasure, P u) ↔ ∀ᵐ u, 0 < u → P u := by
  rw [archMeasure, ae_withDensity_iff (by fun_prop), ae_restrict_iff' measurableSet_Ioi]
  exact eventually_congr (.of_forall fun u => forall_congr' fun h => by simp [archDensity_pos h])

theorem integral_primeMeasure [FiniteDimensional ℝ X] (f : ℝ → X) :
    ∫ u, f u ∂primeMeasure = ∑' n : ℕ, vonMangoldt n • f (log n) := by
  rw [primeMeasure, integral_sum_dirac (by simp)]
  simp [vonMangoldt_nonneg]

omit [NormedSpace ℝ X] in
theorem integrable_primeMeasure_iff : Integrable f primeMeasure ↔ Summable fun n : ℕ => vonMangoldt n * ‖f (log n)‖ := by
  rw [primeMeasure, integrable_sum_dirac_iff (by simp)]
  simp [vonMangoldt_nonneg]

theorem ae_primeMeasure_iff : (∀ᵐ u ∂primeMeasure, P u) ↔ ∀ n : ℕ, IsPrimePow n → P (log n) := by
  rw [primeMeasure, Measure.ae_sum_iff]
  refine forall_congr' fun n => ?_
  by_cases h : IsPrimePow n
  · simp [ae_iff, h, (ArithmeticFunction.vonMangoldt_pos_iff.2 h).not_ge]
  · simp [h, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h]

theorem ae_placeMeasure_iff :
    (∀ᵐ u ∂placeMeasure, P u) ↔ (∀ n : ℕ, IsPrimePow n → P (log n)) ∧ ∀ᵐ u, 0 < u → P u := by
  rw [placeMeasure, ae_add_measure_iff, ae_primeMeasure_iff, ae_archMeasure_iff]

theorem ae_pos : ∀ᵐ u ∂placeMeasure, 0 < u :=
  ae_placeMeasure_iff.2 ⟨fun _ h => log_pos (mod_cast h.one_lt), .of_forall fun _ h => h⟩

theorem ae_arch_pos : ∀ᵐ u ∂archMeasure, 0 < u := (ae_add_measure_iff.1 ae_pos).2

theorem integrable_arch {a : ℝ} (ha : 0 < a) (hσ : 0 < σ) : Integrable (fun u => u ^ a * exp (-σ * u)) archMeasure := by
  have int {a : ℝ} (ha : -1 < a) : IntegrableOn (fun u => u ^ a * exp (-σ * u)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) ha (by norm_num) hσ
  refine integrable_archMeasure_iff.2 (((int (a := a) (by linarith)).add (int (a := a - 1) (by linarith))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => ?_))
  have := archDensity_pos hu
  grw [smul_eq_mul, norm_of_nonneg (by positivity), archDensity_le hu, Pi.add_apply, rpow_sub_one hu.ne']
  exact le_of_eq (by ring)

theorem integrable_prime (hσ : 1 < σ) : Integrable (fun u => exp (-σ * u)) primeMeasure := by
  refine integrable_primeMeasure_iff.2 ((ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ) hσ).norm.congr fun n => ?_)
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [LSeries.norm_term_eq, if_neg hn.ne', Complex.norm_of_nonneg vonMangoldt_nonneg, rpow_def_of_pos (mod_cast hn)]
  simp [exp_neg, div_eq_mul_inv, mul_comm]

theorem mul_exp_le {τ : ℝ} (h : τ < σ) (u : ℝ) : u * exp (-σ * u) ≤ (σ - τ)⁻¹ * exp (-τ * u) := by
  rw [le_inv_mul_iff₀ (sub_pos.2 h), ← mul_assoc, show -τ * u = (σ - τ) * u + -σ * u by ring, exp_add]
  gcongr ?_ * _; linarith [add_one_le_exp ((σ - τ) * u)]

theorem integrable_place (hσ : 1 < σ) : Integrable (fun u => u * exp (-σ * u)) placeMeasure := by
  obtain ⟨τ, h1, h2⟩ := exists_between hσ
  refine .add_measure (((integrable_prime h1).const_mul (σ - τ)⁻¹).mono' (by fun_prop) ?_)
    (by simpa using integrable_arch one_pos (one_pos.trans hσ))
  filter_upwards [(ae_add_measure_iff.1 ae_pos).1] with u hu
  rw [norm_of_nonneg (by positivity)]
  exact mul_exp_le h2 u

theorem integrable_weilMeasure_iff :
    Integrable f weilMeasure ↔ Integrable f placeMeasure ∧ Integrable (fun u => exp (-u) • f (-u)) placeMeasure := by
  rw [weilMeasure, integrable_add_measure, measurableEmbedding_neg.integrable_map_iff,
    integrable_withDensity_ofReal (by fun_prop) (.of_forall fun _ => exp_nonneg _)]
  rfl

theorem integral_weilMeasure (hf : Integrable f weilMeasure) :
    ∫ u, f u ∂weilMeasure = ∫ u, f u + exp (-u) • f (-u) ∂placeMeasure := by
  obtain ⟨h1, h2⟩ := integrable_weilMeasure_iff.1 hf
  rw [weilMeasure, integral_add_measure h1 hf.right_of_add_measure, measurableEmbedding_neg.integral_map,
    integral_withDensity_ofReal (by fun_prop) (.of_forall fun _ => exp_nonneg _), integral_add h1 h2]

theorem placeMeasure_log {n : ℕ} (hn : 0 < n) : placeMeasure {log n} = .ofReal (vonMangoldt n) := by
  rw [placeMeasure, Measure.add_apply, archMeasure, withDensity_absolutelyContinuous _ _ (measure_singleton _), add_zero,
    primeMeasure, Measure.sum_apply _ (by simp), tsum_eq_single n fun k hk => ?_]
  · simp
  rcases k.eq_zero_or_pos with rfl | pos
  · simp
  have : log k ≠ log n := fun e => hk (Nat.cast_injective (log_injOn_pos (by simpa) (by simpa) e))
  simp [this]

theorem weilMeasure_log {n : ℕ} (hn : 0 < n) : weilMeasure.real {log n} = vonMangoldt n := by
  rw [Measure.real, weilMeasure, Measure.add_apply, placeMeasure_log hn, measurableEmbedding_neg.map_apply,
    withDensity_absolutelyContinuous _ _ ((measure_eq_zero_iff_ae_notMem (s := Neg.neg ⁻¹' {log n})).2
      (ae_pos.mono fun u hu (e : -u = log n) => by
      linarith [log_natCast_nonneg n]))]
  simp [vonMangoldt_nonneg]

@[fun_prop] theorem continuous_peak (σ : ℝ) : Continuous (peak σ) := by unfold peak; fun_prop

theorem peak_pos (σ u : ℝ) : 0 < peak σ u := exp_pos _

theorem peak_of_nonneg (h : 0 ≤ u) : peak σ u = exp (-σ * u) := by simp [peak, h]

theorem peak_of_nonpos (h : u ≤ 0) : peak σ u = exp u := by simp [peak, h]

theorem integrable_peak (hσ : 1 < σ) : Integrable (fun u => |u| * peak σ u) weilMeasure := by
  refine integrable_weilMeasure_iff.2 ⟨(integrable_place hσ).congr ?_, (integrable_place one_lt_two).congr ?_⟩ <;>
    filter_upwards [ae_pos] with u hu
  · rw [abs_of_pos hu, peak_of_nonneg hu.le]
  · rw [abs_neg, abs_of_pos hu, peak_of_nonpos (by linarith), smul_eq_mul, mul_left_comm, ← exp_add]; ring_nf

theorem integrable_sub_peak (smooth : ContDiff ℝ 1 f) (supp : HasCompactSupport f) :
    Integrable (fun u => f u - peak 2 u • f 0) weilMeasure := by
  have side (a : ℝ) : ∃ C, ∀ u, ‖f u - exp (a * u) • f 0‖ ≤ C * (|u| * exp (a * u)) := by
    obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) (f := fun u => exp (-(a * u)) • f u)
      (supp.smul_left (f := fun u => exp (-(a * u)))) (by fun_prop) (by simp)
    refine ⟨C, fun u => ?_⟩
    rw [show f u - exp (a * u) • f 0 = exp (a * u) • (exp (-(a * u)) • f u - exp (-(a * 0)) • f 0) by
      simp [smul_sub, exp_neg], norm_smul]
    grw [hC.norm_sub_le u 0]
    simp only [norm_eq_abs, abs_exp, sub_zero]; linarith
  obtain ⟨C, hC⟩ := side (-2)
  obtain ⟨C', hC'⟩ := side 1
  have := smooth.continuous
  refine ((integrable_peak one_lt_two).const_mul (max C C')).mono' (by fun_prop) (.of_forall fun u => ?_)
  rcases le_total 0 u with h | h
  · grw [peak_of_nonneg h, hC, ← le_max_left]
  · simp only [one_mul] at hC'
    grw [peak_of_nonpos h, hC', ← le_max_right]

variable {D : ℝ → ℝ}

theorem integrable_test (hD : Weil.IsTest D) (zero : D 0 = 0) : Integrable D weilMeasure := by
  simpa [zero] using integrable_sub_peak (contDiff_infty.1 hD.1 1) hD.2

theorem pairing_eq_integral (hD : Weil.IsTest D) (zero : D 0 = 0) : Weil.pairing D 0 = ∫ u, D u ∂weilMeasure := by
  have int := integrable_test hD zero
  have h : Integrable (fun u => D u + exp (-u) • D (-u)) (primeMeasure + archMeasure) :=
    (integrable_weilMeasure_iff.1 int).1.add (integrable_weilMeasure_iff.1 int).2
  rw [integral_weilMeasure int, placeMeasure, integral_add_measure h.left_of_add_measure h.right_of_add_measure,
    integral_primeMeasure, integral_archMeasure, Weil.pairing]
  congr 1
  · rw [Weil.finiteTerm, exp_zero, one_mul]
    refine tsum_congr fun n => ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    simp [exp_neg, exp_log (Nat.cast_pos.2 hn), div_eq_inv_mul]
  · simp [Weil.archTerm, zero, archDensity, div_eq_inv_mul]

theorem exists_shrinking (x : ℝ) : ∃ χ : ℕ → ℝ → ℝ,
    (∀ n, Weil.IsTest (χ n) ∧ (∀ u, χ n u ∈ Icc 0 1) ∧ χ n =ᶠ[𝓝 x] 1) ∧
    ∀ (μ : Measure ℝ) (g : ℝ → ℝ), Integrable g μ → Tendsto (fun n => ∫ u, χ n u * g u ∂μ) atTop (𝓝 (μ.real {x} * g x)) := by
  obtain ⟨r, -, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let χ (n : ℕ) : ContDiffBump x := ⟨r n / 2, r n, half_pos (pos n), half_lt_self (pos n)⟩
  refine ⟨fun n => χ n, fun n => ⟨⟨(χ n).contDiff, (χ n).hasCompactSupport⟩, fun u => ⟨(χ n).nonneg, (χ n).le_one⟩,
    (χ n).eventuallyEq_one⟩, fun μ g hg => ?_⟩
  rw [← smul_eq_mul, ← integral_singleton, ← integral_indicator (by simp)]
  refine tendsto_integral_of_dominated_convergence _ (fun n => (χ n).continuous.aestronglyMeasurable.mul hg.1) hg.norm
    (fun n => .of_forall fun u => by grw [norm_mul, norm_of_nonneg (χ n).nonneg, (χ n).le_one, one_mul])
    (.of_forall fun u => tendsto_nhds_of_eventually_eq ?_)
  rcases eq_or_ne u x with rfl | h
  · exact .of_forall fun n => by simp [(χ n).eventuallyEq_one.eq_of_nhds]
  · exact (lim.eventually_le_const (dist_pos.2 h)).mono fun n hn => by simp [h, (χ n).zero_of_le_dist hn]

theorem eventually_plateau_eq {a b : ℝ} (h : a ≤ b) (u : ℝ) : ∀ᶠ w in 𝓝[>] 0, Weil.plateau w a b u = Weil.block a b u := by
  rcases le_or_gt u a with ha | ha
  · filter_upwards [self_mem_nhdsWithin] with w hw
    simp [Weil.plateau_of_le hw h ha, Weil.block_apply, ha.not_gt]
  rcases le_or_gt u b with hb | hb
  · filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 ha)] with w hw
    simp [Weil.plateau_eq_one hw.1 (le_sub_iff_add_le'.1 hw.2) hb, Weil.block_apply, ha, hb]
  · filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 hb)] with w hw
    simp [Weil.plateau_of_ge hw.1 h (le_sub_iff_add_le'.1 hw.2), Weil.block_apply, hb.not_ge]

theorem measure_eq_of_test {μ ν : Measure ℝ} [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (h : ∀ D, Weil.IsTest D → ∫ u, D u ∂μ = ∫ u, D u ∂ν) : μ = ν := by
  refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
  have lim (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
      Tendsto (fun w => ∫ u, Weil.plateau w a b u ∂μ) (𝓝[>] 0) (𝓝 (μ.real (Ioc a b))) := by
    rw [← integral_indicator_one measurableSet_Ioc]
    refine tendsto_integral_filter_of_dominated_convergence (Weil.block a (b + 1)) (.of_forall fun w => by fun_prop) ?_
      (continuous_const.integrableOn_Ioc.integrable_indicator measurableSet_Ioc)
      (.of_forall fun u => tendsto_nhds_of_eventually_eq (eventually_plateau_eq hab.le u))
    filter_upwards [Ioc_mem_nhdsGT one_pos] with w hw
    refine .of_forall fun u => (norm_of_nonneg (Weil.plateau_nonneg hw.1 hab.le u)).trans_le
      ((Weil.plateau_le_block hw.1 hab.le u).trans ?_)
    simp only [Weil.block_apply]; clear * - hw; grind
  exact (measureReal_eq_measureReal_iff measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne).1
    (tendsto_nhds_unique_of_eventuallyEq (lim μ) (lim ν)
      (eventually_nhdsWithin_of_forall fun w hw => h _ (Weil.isTest_plateau hw a b)))

end FontaineMazurTheory.Automorphy.Completion
