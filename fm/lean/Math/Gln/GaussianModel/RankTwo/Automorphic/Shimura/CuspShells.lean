import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Resolvent
import Gln.GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace Automorphic.Shimura
open GaussianFoundations.Ideles Set Complex BoundedContinuousFunction InnerProductSpace
open MeasureTheory hiding integral
variable {F α : Type} [Field F] [NumberField F] [MeasurableSpace α] {μ : Measure α}

theorem hasSum_shells {ℓ : α → ℝ} (m : Measurable ℓ) {f : α → ℂ} (i : Integrable f μ) (z : ∀ y, 0 ≤ ℓ y → f y = 0) (J : ℕ) :
    HasSum (fun n : ℕ => ∫ y in {y | ℓ y + (n + 1) ∈ Ico (0 : ℝ) J}, f y ∂μ) (J * ∫ y, f y ∂μ) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have s (n : ℕ) : MeasurableSet {y | ℓ y + (n + 1) ∈ Ico (J : ℝ) (J + 1)} := m.add_const _ measurableSet_Ico
    convert! ih.add (hasSum_integral_iUnion s ((pairwise_disjoint_on _).2 fun a b l => ?_) i.integrableOn) using 1
    · funext n
      rw [← setIntegral_union (by grind) (s n) i.integrableOn i.integrableOn]
      congr 2; rw [Nat.cast_succ, ← Ico_union_Ico_eq_Ico J.cast_nonneg (lt_add_one _).le]; rfl
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y n => z y (not_lt.1 fun l => n ?_), Nat.cast_succ, add_one_mul]
      have p : 0 < J - ℓ y := sub_pos.2 (l.trans_le J.cast_nonneg)
      obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 p)
      have := (Nat.ceil_eq_iff n.succ_ne_zero).1 e
      exact mem_iUnion.2 ⟨n, by simp at this; grind⟩
    · have : (a + 1 : ℝ) ≤ b := mod_cast l
      grind

theorem exists_toLp {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (u : ℕ → H) {b : ℕ → α → ℂ} (m : ∀ n, Measurable (b n))
    (l : ∀ c : ℕ →₀ ℂ, ∫⁻ y, ‖∑ n ∈ c.support, c n * b n y‖ₑ ^ 2 ∂μ ≤ .ofReal (quad (fun n m => ⟪u m, u n⟫_ℂ) c).re) :
    ∃ A : H →L[ℂ] Lp ℂ 2 μ, ‖A‖ ≤ 1 ∧ ∀ n, A (u n) =ᵐ[μ] b n := by
  have i (n) : MemLp (b n) 2 μ := (memLp_two_iff_integrable_sq_norm (m n).aestronglyMeasurable).2
    ⟨((m n).norm.pow_const 2).aestronglyMeasurable, by simpa [HasFiniteIntegral] using (l (.single n 1)).trans_lt ENNReal.ofReal_lt_top⟩
  refine have ⟨A, l, e⟩ := exists_contraction (E := Lp ℂ 2 μ) u (fun n => (i n).toLp) fun c => ?_; ⟨A, l, fun n => e n ▸ (i n).coeFn_toLp⟩
  have : ∀ᵐ y ∂μ, Finsupp.linearCombination ℂ (fun n => (i n).toLp) c y = Finsupp.linearCombination ℂ (b · y) c := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]; exact Lp.coeFn_zero ..
    | add c d p q => simp only [map_add]; exact (Lp.coeFn_add ..).trans (.add p q)
    | single n z => simp only [Finsupp.linearCombination_single]; exact (Lp.coeFn_smul ..).trans ((i n).coeFn_toLp.const_smul z)
  generalize Finsupp.linearCombination ℂ (fun n => (i n).toLp) c = f at this
  rw [norm_combination, norm_eq_sqrt_re_inner (𝕜 := ℂ)]
  obtain h | h := ENNReal.ofReal_le_ofReal_iff'.1 (le_trans (a := .ofReal (RCLike.re ⟪f, f⟫_ℂ)) (by
    grw [RCLike.re_le_norm, ofReal_norm, L2.inner_def, enorm_integral_le_lintegral_enorm]
    exact lintegral_mono_ae (this.mono fun y e => by simp only [e, RCLike.inner_apply, enorm_mul, RCLike.enorm_conj, sq]; rfl)) (l c))
  · exact Real.sqrt_le_sqrt h
  · exact (Real.sqrt_eq_zero_of_nonpos h).trans_le (Real.sqrt_nonneg _)

theorem SatisfiesWaveEquation.order {M T σ : ℝ} {G} (h : SatisfiesWaveEquation M G) (p : 0 < M) {ϖ : Class F} (q : 0 < pos ϖ) {b : Class F → ℂ} (mb : Measurable b) (o : ∀ y, T ≤ pos y → b y = 0)
    (l : ∀ c : ℕ →₀ ℂ, ∫⁻ y in {y | T ≤ pos y}, ‖∑ n ∈ c.support, c n * b (y / ϖ ^ n)‖ₑ ^ 2 ≤ .ofReal (quad G c).re)
    (κ : Class F →ᵇ ℂ) (k : ∀ y (n : ℕ), κ (y * ϖ ^ n) = κ y) {D : ℂ → ℂ} (m : MeromorphicOn D {w | 0 ≤ w.re})
    (e : ∀ w : ℂ, σ < w.re → (Integrable fun y => b y * (κ y * exp (w * (pos y / pos ϖ : ℝ)))) ∧ D w = ∫ y, b y * (κ y * exp (w * (pos y / pos ϖ : ℝ))))
    {z : ℂ} (r : z.re = 0) : (-1 : ℤ) ≤ meromorphicOrderAt D z ∧ (Real.sin z.im ≠ 0 → 0 ≤ meromorphicOrderAt D z) := by
  obtain ⟨H, _, _, _, u, rfl⟩ := h.exists_vectors
  refine order_of_tendsto (m z r.ge) r (h.tendsto p m r (σ := σ) (C := ‖κ‖ * √(pos ϖ)) fun J => ?_)
  set E : Set (Class F) := pos ⁻¹' Ico T (T + J * pos ϖ)
  have mE : MeasurableSet E := continuous_pos.measurable measurableSet_Ico
  have vol : volume E = .ofReal (J * pos ϖ) := by rw [Facts.measurePreserving_pos.measure_preimage nullMeasurableSet_Ico]; simp
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 (vol ▸ ENNReal.ofReal_ne_top)
  obtain ⟨A, n, a⟩ := exists_toLp (μ := volume.restrict E) u (fun n => mb.fun_comp (measurable_div_const (ϖ ^ n))) fun c => (lintegral_mono_set fun _ => And.left).trans (l c)
  obtain ⟨η, real, x⟩ : ∃ η : Class F →ᵇ ℂ, (∀ y, (η y).im = 0) ∧ ∀ y ∈ E, η y = (pos y / pos ϖ - 1 : ℝ) :=
    ⟨(mkOfCompact ⟨fun t : Icc T (T + J * pos ϖ) => ((t / pos ϖ - 1 : ℝ) : ℂ), by fun_prop⟩).compContinuous
      ⟨fun y => projIcc _ _ (le_add_of_nonneg_right (by positivity)) (pos y), by fun_prop⟩, fun _ => ofReal_im _, fun y i => by simp [projIcc_of_mem _ (Ico_subset_Icc_self i)]⟩
  have ex (w : ℂ) (y) : NormedSpace.exp (w • η) y = exp (w * η y) := by
    rw [exp_eq_exp_ℂ]
    exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (w • η)).mapL (evalCLM ℂ y)).unique (by simpa using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (w * η y))
  let B : (Class F →ᵇ ℂ) →L[ℂ] Lp ℂ 2 (volume.restrict E) →L[ℂ] ℂ := (innerSL ℂ).comp ((toLp 2 _ ℂ).comp (starL ℂ).toContinuousLinearMap)
  refine ⟨fun w => B (κ * NormedSpace.exp (w • η)) ∘L A,
    .clm_comp (B.differentiable.comp (.const_mul (fun w => (hasDerivAt_exp_smul_const η w).differentiableAt) κ)) (differentiable_const A), ?_, fun w s => ?_⟩
  · have : ‖NormedSpace.exp (z • η)‖ ≤ 1 := (norm_le zero_le_one).2 fun y => by simp [ex, norm_exp, r, real]
    grw [ContinuousLinearMap.opNorm_comp_le, n]
    simp only [B, ContinuousLinearMap.comp_apply, innerSL_apply_norm]
    grw [ContinuousLinearMap.le_opNorm, toLp_norm_le, ContinuousLinearEquiv.coe_coe, starL_apply, norm_star, norm_mul_le, this]
    rw [measureUnivNNReal, Measure.restrict_apply_univ, vol, ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat,
      ← one_div, ← Real.sqrt_eq_rpow, Real.sqrt_mul' _ q.le]
    exact le_of_eq (by ring)
  rw [(e w s).2]
  refine (hasSum_shells (ℓ := fun y => (pos y - T) / pos ϖ) (by fun_prop) (e w s).1 (fun y l => by rw [o y (by simpa [le_div_iff₀ q] using l), zero_mul]) J).congr_fun fun n => ?_
  rw [show {y : Class F | (pos y - T) / pos ϖ + (n + 1) ∈ Ico (0 : ℝ) J} = (· * ϖ ^ (n + 1)) ⁻¹' E by
    ext y; simp [E, div_add' _ _ _ q.ne', le_div_iff₀ q, div_lt_iff₀ q]; grind]
  simp only [B, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [L2.inner_def, integral_congr_ae (g := fun y => b (y / ϖ ^ (n + 1)) * (κ y * exp (w * η y))), ← integral_const_mul,
    ← (measurePreserving_mul_right volume (ϖ ^ (n + 1))).setIntegral_preimage_emb (measurableEmbedding_mulRight _)]
  · refine setIntegral_congr_fun (measurable_mul_const _ mE) fun y i => ?_
    rw [k, x _ i, mul_div_cancel_right, mul_left_comm, mul_left_comm _ (κ y), ← exp_nat_mul, ← exp_add, pos_mul, pos_pow, add_div, mul_div_cancel_right₀ _ q.ne']
    push_cast; ring_nf
  · filter_upwards [a (n + 1), coeFn_toLp 2 (volume.restrict E) ℂ (star (κ * NormedSpace.exp (w • η)))] with y a c
    exact congr(⟪$c, $a⟫_ℂ).trans (by simp [ex, mul_comm])

end Automorphic.Shimura
