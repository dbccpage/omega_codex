import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RealFiniteParts

noncomputable section
namespace SteinbergRankThree.Separation
open Filter Topology MeasureTheory Metric

variable [Datum] {R r c ε : ℝ} {f g : Addr → ℝ}

instance : (volume : Measure RealAddress).IsAddHaarMeasure :=
  have : (volume : Measure (Fin 3 → Fin 3 → ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  Measure.pi.isAddHaarMeasure _

instance : BorelSpace RealAddress :=
  have : BorelSpace (Fin 3 → Fin 3 → ℝ) := Pi.borelSpace
  Pi.borelSpace

instance : SigmaFinite (volume : Measure RealAddress) := Measure.IsAddHaarMeasure.sigmaFinite _

def ballProb : Measure RealAddress := (volume (closedBall (0 : RealAddress) 1))⁻¹ • volume.restrict (closedBall 0 1)

instance : IsProbabilityMeasure ballProb :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne

theorem mean_eq_integral (R f) : mean R f = ∫ v, f (re (R • v)) ∂ballProb := setAverage_eq' ..
theorem ae_ballProb (R : ℝ) : ∀ᵐ v ∂ballProb, ‖R • v‖ ≤ |R| := Measure.ae_smul_measure (ae_restrict_of_forall_mem measurableSet_closedBall fun v h =>
  (norm_smul R v).trans_le (mul_le_of_le_one_right (abs_nonneg R) (mem_closedBall_zero_iff.1 h))) _
theorem integrable_ballProb (h : Continuous f) (R : ℝ) : Integrable (fun v => f (re (R • v))) ballProb :=
  Integrable.smul_measure (ContinuousOn.integrableOn_compact (μ := volume) (f := fun v => f (re (R • v))) (isCompact_closedBall 0 1) (by fun_prop))
    (ENNReal.inv_ne_top.2 (measure_closedBall_pos _ _ one_pos).ne')

@[simp] theorem mean_const (R c) : mean R (fun _ => c) = c := by simp [mean_eq_integral]
@[simp] theorem mean_zero (f) : mean 0 f = f 0 := by simp [mean_eq_integral]
theorem mean_congr (h : ∀ v, ‖v‖ ≤ |R| → f (re v) = g (re v)) : mean R f = mean R g := by
  simp only [mean_eq_integral]; exact integral_congr_ae ((ae_ballProb R).mono fun _ => h _)
theorem mean_neg (R) (f : Addr → ℝ) : mean R (fun t => -f t) = -mean R f := by simp only [mean_eq_integral, integral_neg]
theorem mean_const_mul (R c) (f : Addr → ℝ) : mean R (fun t => c * f t) = c * mean R f := by simp only [mean_eq_integral, integral_const_mul]
theorem mean_mul_const (R c) (f : Addr → ℝ) : mean R (fun t => f t * c) = mean R f * c := by simp only [mean_eq_integral, integral_mul_const]
theorem mean_div (R c) (f : Addr → ℝ) : mean R (fun t => f t / c) = mean R f / c := mean_mul_const ..
theorem mean_comp_neg (R) (f : Addr → ℝ) : mean R (fun t => f (-t)) = mean R f := by
  have h := (Measure.measurePreserving_neg (volume : Measure RealAddress)).setIntegral_preimage_emb measurableEmbedding_neg (fun v => f (re (R • v))) (closedBall 0 1)
  simp only [mean, setAverage_eq, ← h]; simp
theorem mean_add (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : mean R (fun t => f t + g t) = mean R f + mean R g := by
  simp only [mean_eq_integral, integral_add (integrable_ballProb a R) (integrable_ballProb b R)]
theorem mean_sub (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : mean R (fun t => f t - g t) = mean R f - mean R g := by
  simp only [mean_eq_integral, integral_sub (integrable_ballProb a R) (integrable_ballProb b R)]
theorem mean_sum {I : Type*} (s : Finset I) {f : I → Addr → ℝ} (a : ∀ i, Continuous (f i) := by fun_prop) :
    mean R (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, mean R (f i) := by simp only [mean_eq_integral, integral_finsetSum s fun i _ => integrable_ballProb (a i) R]

theorem mean_nonneg (h : ∀ t, 0 ≤ f t) : 0 ≤ mean R f := integral_nonneg fun _ => h _
theorem mean_mono (h : ∀ v, ‖v‖ ≤ |R| → f (re v) ≤ g (re v)) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) : mean R f ≤ mean R g := by
  simp only [mean_eq_integral]; exact integral_mono_ae (integrable_ballProb a R) (integrable_ballProb b R) ((ae_ballProb R).mono fun _ => h _)
theorem mean_le (h : ∀ v, ‖v‖ ≤ |R| → f (re v) ≤ c) (a : Continuous f := by fun_prop) : mean R f ≤ c := (mean_mono (g := fun _ => c) h).trans_eq (mean_const ..)
theorem le_mean (h : ∀ v, ‖v‖ ≤ |R| → c ≤ f (re v)) (a : Continuous f := by fun_prop) : c ≤ mean R f := (mean_const R c).ge.trans (mean_mono h)
theorem mean_le_add {k : Addr → ℝ} (h : ∀ v, ‖v‖ ≤ |R| → f (re v) ≤ g (re v) + k (re v))
    (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) (c : Continuous k := by fun_prop) : mean R f ≤ mean R g + mean R k :=
  (mean_mono (g := fun t => g t + k t) h).trans_eq (mean_add b c)
theorem mean_le_add_const (h : ∀ v, ‖v‖ ≤ |R| → f (re v) ≤ g (re v) + c) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) :
    mean R f ≤ mean R g + c := by simpa using mean_le_add (k := fun _ => c) h
theorem abs_mean_le (h : ∀ v, ‖v‖ ≤ |R| → |f (re v)| ≤ c) : |mean R f| ≤ c := by
  simpa [mean_eq_integral] using norm_integral_le_of_norm_le_const (f := fun v => f (re (R • v))) ((ae_ballProb R).mono fun _ => h _)
theorem abs_mean_le_mean (R f) : |mean R f| ≤ mean R fun t => |f t| := abs_integral_le_integral_abs
theorem abs_mean_sub_le (h : ∀ v, ‖v‖ ≤ |R| → |f (re v) - g (re v)| ≤ c) (a : Continuous f := by fun_prop) (b : Continuous g := by fun_prop) :
    |mean R f - mean R g| ≤ c := by rw [← mean_sub a b]; exact abs_mean_le h
theorem abs_mean_sub_const_le (h : ∀ v, ‖v‖ ≤ |R| → |f (re v) - c| ≤ ε) (a : Continuous f := by fun_prop) : |mean R f - c| ≤ ε := by
  simpa using abs_mean_sub_le (g := fun _ => c) h
theorem exists_le_mean (R f) (a : Continuous f := by fun_prop) : ∃ v, ‖v‖ ≤ |R| ∧ f (re v) ≤ mean R f :=
  exists_notMem_null_le_integral (integrable_ballProb a R) (ae_ballProb R) |>.imp' (R • ·) fun v h => ⟨not_not.1 h.1, h.2.trans (mean_eq_integral ..).ge⟩
theorem exists_mean_le (R f) (a : Continuous f := by fun_prop) : ∃ v, ‖v‖ ≤ |R| ∧ mean R f ≤ f (re v) := by
  simpa [mean_neg] using exists_le_mean R fun t => -f t

theorem mul_ballProb_le (R c) (h : ∀ t, 0 ≤ f t) (a : Continuous f := by fun_prop) : c * ballProb.real {v | c ≤ f (re (R • v))} ≤ mean R f :=
  mean_eq_integral R f ▸ mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => h _) (integrable_ballProb a R) c

@[fun_prop] theorem continuous_mean {X : Type*} [TopologicalSpace X] {R : X → ℝ} {f : X → Addr → ℝ} (a : Continuous R) (b : Continuous fun x : X × Addr => f x.1 x.2) :
    Continuous fun x => mean (R x) (f x) := by
  simp only [mean, setAverage_eq]
  refine Continuous.const_smul (continuous_iff_continuousAt.2 fun x => ?_) (volume.real (closedBall (0 : RealAddress) 1))⁻¹
  have c : Continuous fun p : X × RealAddress => f p.1 (re (R p.1 • p.2)) := b.comp (f := fun p : X × RealAddress => (p.1, re (R p.1 • p.2))) (by fun_prop)
  have i y : IntegrableOn (fun v => f y (re (R y • v))) (closedBall 0 1) := (c.comp (.prodMk_right y)).continuousOn.integrableOn_compact (isCompact_closedBall ..)
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (volume.real (closedBall (0 : RealAddress) 1))
  obtain ⟨U, m, u⟩ := (isCompact_closedBall (0 : RealAddress) 1).mem_uniformity_of_prod (f := fun y v => f y (re (R y • v))) c.continuousOn (Set.mem_univ x) (dist_mem_uniformity d)
  filter_upwards [nhdsWithin_univ x ▸ m] with y h
  rw [dist_eq_norm, ← integral_sub (i y) (i x)]
  exact (norm_setIntegral_le_of_norm_le_const (C := δ) measure_closedBall_lt_top fun v k => le_of_lt (u y h v k)).trans_lt (by rwa [mul_comm])

theorem mean_comm (R r) (f : Addr → Addr → ℝ) (a : Continuous fun x : Addr × Addr => f x.1 x.2 := by fun_prop) :
    mean R (fun t => mean r fun s => f t s) = mean r fun s => mean R fun t => f t s := by
  simp only [mean, setAverage_eq, integral_smul]
  rw [integral_integral_swap]
  rw [Measure.prod_restrict]
  exact (a.comp (f := fun p : RealAddress × RealAddress => (re (R • p.1), re (r • p.2))) (by fun_prop)).continuousOn.integrableOn_compact
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))

omit [Datum] in
theorem integral_near_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {n : ℕ} (p : n ≠ 0) {f : X → ℝ} (a : Integrable f μ)
    {s : Fin n → Set X} {c : Fin n → ℝ} (m : ∀ i, MeasurableSet (s i)) (d : Pairwise fun i j => Disjoint (s i) (s j)) (v : ∀ i, μ.real (s i) = (n : ℝ)⁻¹)
    (h : ∀ i, ∀ x ∈ s i, |f x - c i| ≤ ε) : |∫ x, f x ∂μ - (∑ i, c i) / n| ≤ ε := by
  have u : ∀ᵐ x ∂μ, x ∈ ⋃ i, s i := (mem_ae_iff_prob_eq_one (.iUnion m)).2 <| (ENNReal.toReal_eq_one_iff _).1 <|
    (measureReal_iUnion_fintype d m).trans (by simp [v, p])
  have k i : |∫ x in s i, f x ∂μ - c i / n| ≤ ε / n := by
    simpa [integral_sub a.integrableOn (integrable_const _), v, div_eq_mul_inv, mul_comm] using
      norm_setIntegral_le_of_norm_le_const (f := fun x => f x - c i) (measure_lt_top μ _) (h i)
  rw [integral_eq_setIntegral u, integral_iUnion_fintype m d fun _ => a.integrableOn, Finset.sum_div, ← Finset.sum_sub_distrib]
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_sum fun i _ => k i]
  simp [mul_div_cancel₀, p]

theorem exists_cubes {m : ℕ} (p : (0 : ℝ) < m) : ∃ c : Fin (m ^ Module.finrank ℝ RealAddress) → RealAddress,
    (∀ i, (m : ℝ)⁻¹ + ‖c i‖ ≤ 1) ∧ Pairwise fun i j => (m : ℝ)⁻¹ + (m : ℝ)⁻¹ ≤ dist (c i) (c j) := by
  classical
  have e : Fin (m ^ Module.finrank ℝ RealAddress) ≃ (NumberField.InfinitePlace E → Fin 3 → Fin 3 → Fin m) :=
    Fintype.equivOfCardEq (by simp [Module.finrank_pi_fintype]; ring)
  refine ⟨fun k w i j => (2 * (e k w i j).1 + 1 - m) / m, fun k => ?_, fun k l n => ?_⟩
  · simp only [← le_sub_iff_add_le', pi_norm_le_iff_of_nonempty]
    intro w i j
    have a : ((e k w i j).1 + 1 : ℝ) ≤ m := mod_cast (e k w i j).2
    rw [norm_div, Real.norm_natCast, div_le_iff₀ p, sub_mul, inv_mul_cancel₀ p.ne', Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(e k w i j).1.cast_nonneg (α := ℝ)]
  · obtain ⟨w, i, j, h⟩ : ∃ w i j, e k w i j ≠ e l w i j := by simpa only [ne_eq, funext_iff, not_forall] using e.injective.ne n
    grw [← dist_le_pi_dist _ _ w, ← dist_le_pi_dist _ _ i, ← dist_le_pi_dist _ _ j]
    have a : 1 ≤ |((e k w i j).1 - (e l w i j).1 : ℝ)| := Nat.pairwise_one_le_dist (Fin.val_injective.ne h)
    rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, le_div_iff₀ p, add_mul, inv_mul_cancel₀ p.ne']
    grind

theorem exists_finite_mean (R : ℝ) {V : Set Addr} (h : V ∈ 𝓝 0) : ∃ (n : ℕ) (v : Fin n → RealAddress), n ≠ 0 ∧ (∀ i, ‖v i‖ ≤ |R|) ∧
    ∀ (f : Addr → ℝ) ε, Continuous f → (∀ u, ∀ t ∈ V, |f (u + t) - f u| ≤ ε) → |mean R f - (∑ i, f (re (v i))) / n| ≤ ε := by
  classical
  obtain ⟨δ, d, k⟩ := exists_re_mem h
  obtain ⟨m, l⟩ := exists_nat_gt (|R| / δ)
  have p : (0 : ℝ) < m := l.trans_le' (by positivity)
  obtain ⟨c, a, b⟩ := exists_cubes p
  have s i : ball (c i) (m : ℝ)⁻¹ ⊆ closedBall 0 1 := ball_subset_closedBall.trans (closedBall_subset_closedBall' (by simpa using a i))
  have q : m ^ Module.finrank ℝ RealAddress ≠ 0 := pow_ne_zero _ (mod_cast p.ne')
  refine ⟨_, fun i => R • c i, q, fun i => ?_, fun f ε u e => ?_⟩
  · exact (norm_smul R _).trans_le (mul_le_of_le_one_right (abs_nonneg R) (by linarith [a i, inv_pos.2 p]))
  refine mean_eq_integral R f ▸ integral_near_sum q (integrable_ballProb u R) (s := fun i => ball (c i) (m : ℝ)⁻¹) (fun _ => measurableSet_ball)
    (fun i j n => ball_disjoint_ball (b n)) (fun i => ?_) fun i x n => ?_
  · rw [measureReal_def, ballProb, Measure.smul_apply, Measure.restrict_eq_self _ (s i), Measure.addHaar_ball_of_pos _ _ (inv_pos.2 p),
      ← Measure.addHaar_unitClosedBall_eq_addHaar_unitBall, smul_eq_mul, mul_left_comm,
      ENNReal.inv_mul_cancel (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne]
    simp
  · simpa [smul_sub] using e (re (R • c i)) _ (k (R • (x - c i)) (by
      grw [norm_smul, mem_ball_iff_norm.1 n]; exact ((div_lt_comm₀ d p).1 l).le))

end SteinbergRankThree.Separation
