import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.DecreasingFamily
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Product

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {G : Ground Λ} {w w' x : RealFiltration G.Sub} {R R' V a b t H : ℝ} {α : Type*}

theorem tail_anti (h : R' ≤ R) (w : RealFiltration G.Sub) : tail G R w ≤ tail G R' w :=
  RealFiltration.antitone_step _ (by linarith)

theorem val_tail_le (h : w.IsGaussian) (R : ℝ) : val (tail G R w) ≤ exp (-R) := by
  rw [tail_eq_stack, val_stack (antitone_level w)]
  exact mul_le_of_le_one_right (exp_pos _).le ((setIntegral_le_integral (integrable_level h)
    (.of_forall fun _ => exp_mul_val_nonneg ..)).trans_eq (integral_level h))

theorem le_val_tail (h : w.IsGaussian) (R : ℝ) : exp (-R) * (1 - exp (‖w‖ ^ 2 - R)) ≤ val (tail G R w) := by
  rw [tail_eq_stack, val_stack (antitone_level w)]
  gcongr
  linarith [intervalIntegral.integral_Iic_add_Ioi (b := R) (integrable_level h).integrableOn
    (integrable_level h).integrableOn, integral_level h, integral_Ioi_level_le h R]

theorem val_tail_inf_le (h : w.IsGaussian) (R : ℝ) (N : G.Sub) :
    val (tail G R w ⊓ G.tensor.left N) ≤ exp (-R) * tailShare w N := by
  rw [tail_eq_stack, stack_inf_left (antitone_level w),
    val_stack (S := fun T => level w T ⊓ N) ((antitone_level w).inf antitone_const), tailShare_eq]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (integrable_exp_mul_val_inf (integrable_level h) (antitone_level w) N)
    (.of_forall fun _ => exp_mul_val_nonneg ..)) (exp_pos _).le

theorem tailShare_nonneg (w : RealFiltration G.Sub) (N : G.Sub) : 0 ≤ tailShare w N :=
  integral_nonneg fun _ => exp_mul_val_nonneg ..

theorem tailShare_le_one (h : w.IsGaussian) (N : G.Sub) : tailShare w N ≤ 1 := by
  rw [tailShare_eq, ← integral_level h]
  exact integral_mono_of_nonneg (.of_forall fun _ => exp_mul_val_nonneg ..) (integrable_level h)
    (.of_forall fun T => mul_le_mul_of_nonneg_left (val_mono inf_le_left) (exp_pos T).le)

theorem tailShare_step_le (h : x.JointlyGaussian w) (hV : ‖x‖ ^ 2 ≤ V) (ht : 0 ≤ t) (le : ⟪x, w⟫ + t ≤ a) :
    tailShare w (x.step a) ≤ exp (-t ^ 2 / (2 * V)) := by
  obtain ⟨Ω, _, μ, J, X, W, hx, hw⟩ := exists_jointLaw x w
  rw [tailShare_eq, ← setIntegral_univ]
  simp only [level, ((hw.step _).inf (hx.step a)).val_eq]
  exact setIntegral_le_exp_neg hx hw h 1 0 ((sq_nonneg _).trans hV) ht (by linarith) .univ
    fun T ω hω => ⟨hω.1, by linarith [hω.2.out]⟩

theorem relVal_tail_step_le (h : x.JointlyGaussian w) (hV : ‖x‖ ^ 2 ≤ V) (ht : 0 ≤ t) (le : a + t ≤ ⟪x, w⟫)
    (R : ℝ) : relVal (tail G R w) (G.tensor.left (x.step a)) ≤ exp (-R) * exp (-t ^ 2 / (2 * V)) := by
  obtain ⟨Ω, _, μ, J, X, W, hx, hw⟩ := exists_jointLaw x w
  rw [tail_eq_stack, relVal_stack_left (antitone_level w)]
  simp only [level, (hw.step _).relVal_eq (hx.step a)]
  gcongr
  exact setIntegral_le_exp_neg hx hw h (-1) 0 ((sq_nonneg _).trans hV) ht (by linarith) measurableSet_Iic
    fun T ω hω => ⟨hω.1, by linarith [(not_le.1 hω.2 : X ω < a)]⟩

theorem relVal_tail_tail_le (h : w.JointlyGaussian w') (hV : dist w w' ^ 2 ≤ V) (ht : 0 ≤ t)
    (le : V / 2 + t ≤ b) (R : ℝ) :
    relVal (tail G R w) (tail G (R - b) w') ≤ exp (-R) * exp (-t ^ 2 / (2 * V)) := by
  obtain ⟨Ω, _, μ, J, X, W, hx, hw⟩ := exists_jointLaw w' w
  have nonneg := (sq_nonneg _).trans hV
  rw [dist_comm, EuclideanCone.dist_sq_eq] at hV
  rw [tail_eq_stack, tail_eq_stack, stack_sub,
    relVal_stack (antitone_level w) fun _ _ h => antitone_level w' (sub_le_sub_right h b)]
  simp only [level, (hw.step _).relVal_eq (hx.step _)]
  gcongr
  exact setIntegral_le_exp_neg hx hw (jointlyGaussian_symm h) (-1) 1 nonneg ht (by linarith) measurableSet_Iic
    fun T ω hω => ⟨hω.1, by linarith [hω.1.out, (not_le.1 hω.2 : X ω < T - b + ‖w'‖ ^ 2 / 2)]⟩

theorem val_sup_tail_sub_le (s : Finset α) (w : α → RealFiltration G.Sub) (hb : 0 ≤ b) (R : ℝ) :
    val (s.sup fun i => tail G (R - b) (w i)) ≤ exp b * val (s.sup fun i => tail G R (w i)) := by
  rw [sup_tail_eq_stack, sup_tail_eq_stack]
  exact val_stack_sub_le (antitone_finsetSup s fun i => antitone_level (w i)) hb R

theorem relVal_tail_sub_le (h : w.IsGaussian) (hb : 0 ≤ b) (R : ℝ) :
    relVal (tail G (R - b) w) (tail G R w) ≤ exp (-R) * (exp b - 1) := by
  have := val_stack_sub_le (antitone_level w) hb R
  rw [← tail_eq_stack, ← tail_eq_stack] at this
  rw [relVal_of_ge (tail_anti (by linarith) w)]
  nlinarith [val_tail_le h R, one_le_exp hb]

theorem uniformContinuous_tail {w : ℝ → RealFiltration G.Sub} (h : ∀ u v, (w u).JointlyGaussian (w v))
    (hw : UniformContinuous w) (R : ℝ) : UniformContinuous fun u => tail G R (w u) := by
  refine Metric.uniformContinuous_iff.2 fun ε pos => ?_
  have lim : Tendsto (fun t : ℝ => exp (-R) * (2 * t) + exp (-R) * (exp (t ^ 3 / 2 + t) - 1)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  obtain ⟨t, small, ht : 0 < t⟩ := ((lim.eventually_lt_const (half_pos pos)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, near⟩ := Metric.uniformContinuous_iff.1 hw √(t ^ 3) (by positivity)
  have e : exp (-t ^ 2 / (2 * t ^ 3)) ≤ 2 * t := by
    rw [show -t ^ 2 / (2 * t ^ 3) = -(2 * t)⁻¹ by field_simp, exp_neg]
    exact inv_le_of_inv_le₀ (by positivity) (by linarith [add_one_le_exp (2 * t)⁻¹])
  have key : ∀ u v, dist u v < δ → relVal (tail G R (w u)) (tail G R (w v)) < ε / 2 := fun u v lt => by
    linarith [relVal_triangle (tail G R (w u)) (tail G (R - (t ^ 3 / 2 + t)) (w v)) (tail G R (w v)),
      relVal_tail_tail_le (h u v) ((lt_sqrt dist_nonneg).1 (near lt)).le ht.le le_rfl R,
      relVal_tail_sub_le (isGaussian_of_jointlyGaussian (h v v)) (b := t ^ 3 / 2 + t) (by positivity) R,
      mul_le_mul_of_nonneg_left e (exp_pos (-R)).le]
  refine ⟨δ, hδ, fun u v lt => ?_⟩
  rw [dist_eq_relVal_add_relVal]
  linarith [key u v lt, key v u (by rwa [dist_comm])]

theorem red_tail_le {δ : Λ} (h : CongruentMod δ w w') (hδ : 0 < δ) (hb : 0 ≤ b) (R : ℝ) :
    (tail G R w).red (b • δ) ≤ (tail G (R - b) w').red (b • δ) := by
  rw [tail, tail, ← h.norm_eq hδ, ← add_sub_right_comm]
  exact (G.tensor.congruentMod_sum hδ.le h (.refl δ _)).red_le hδ.le _ hb

theorem degGE_tail (h : w.IsGaussian) (hH : StepHtLE w H) (R : ℝ) : (tail G R w).DegGE (-(exp (-R) * H)) := by
  have := hH.nonneg
  have total : ∫⁻ a, .ofReal (exp a) ∂w.law = .ofReal (exp (‖w‖ ^ 2 / 2)) := by
    have e := congrFun (ProbabilityTheory.mgf_fun_id_gaussianReal (μ := 0) (v := (‖w‖ ^ 2).toNNReal)) 1
    simp only [ProbabilityTheory.mgf, one_mul, mul_one, zero_add, one_pow, coe_toNNReal _ (sq_nonneg _)] at e
    rw [h, ← ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (e.trans_ne (exp_ne_zero _)))
      (.of_forall fun _ => (exp_pos _).le), e]
  rw [← Bundle.Sub.height_le_iff (by positivity), tail, Tensor.step_sum_eq_along]
  refine (G.tensor.height_along_le htLE_exponential (monotone_comp_sub w.antitone_step _)).trans ?_
  rw [← (measurableEmbedding_subLeft _).lintegral_map fun a => (w.step a).height, map_law_exponential,
    lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (measurable_height_step w)]
  calc _ ≤ ENNReal.ofReal (exp (-(R + ‖w‖ ^ 2 / 2))) * (.ofReal H * ∫⁻ a, .ofReal (exp a) ∂w.law) :=
        mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans (hH.lintegral_le (by fun_prop)))
    _ = _ := by
      rw [total, ← ENNReal.ofReal_mul this, ← ENNReal.ofReal_mul (exp_pos _).le, mul_left_comm, ← exp_add]
      congr 1
      ring_nf

theorem tailShare_sup_le {K : Set (RealFiltration G.Sub)} (flat : IsFlat K) (h : w.IsGaussian) (hw : w ∈ K)
    {s : Finset α} {x : α → RealFiltration G.Sub} (hx : ∀ i ∈ s, x i ∈ K) (b : α → ℝ) :
    tailShare w (s.sup fun i => (x i).step (b i)) ≤ ∑ i ∈ s, tailShare w ((x i).step (b i)) := by
  obtain ⟨Ω, _, μ, J, X, var⟩ := exists_jointLaw_of_isFlat flat
  have int := integrable_exp_mul_val_inf (integrable_level h) (antitone_level w)
  simp only [tailShare_eq]
  rw [← integral_finsetSum _ fun _ _ => int _]
  refine integral_mono (int _) (integrable_finsetSum _ fun _ _ => int _) fun T => ?_
  simp only [← Finset.mul_sum, level]
  gcongr
  have ev := (var w hw).step (T + ‖w‖ ^ 2 / 2)
  rw [(ev.inf (.finsetSup fun i hi => (var _ (hx i hi)).step (b i))).val_eq, Set.inter_iUnion₂]
  exact (measureReal_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun i hi => (ev.inf ((var _ (hx i hi)).step (b i))).val_eq.ge)

end FontaineMazurTheory.FirstCurve
