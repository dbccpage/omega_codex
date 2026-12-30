import Mathlib

noncomputable section

namespace SteinbergRankThree.Analysis.Phase

open MeasureTheory Filter Topology Metric UnitAddTorus

variable {T : Type} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]

theorem integrable_continuous {E : Type} [NormedAddCommGroup E] (f : C(T, E)) (ν : Measure T) [IsFiniteMeasure ν] : Integrable f ν :=
  f.2.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem exists_bumps {ν : Measure T} [IsFiniteMeasure ν] (u : C(T, ℂ)) (h : ∀ z, ∀ᵐ y ∂ν, u y ≠ z) {η : ℝ} (p : 0 < η) :
    ∃ ε > 0, ∃ s : Finset C(T, ℝ), ∀ x, ∃ f ∈ s, (∀ y, 0 ≤ f y) ∧ ∫ y, f y ∂ν ≤ η ∧ ∀ y, dist (u y) (u x) < ε → 1 ≤ f y := by
  classical
  let f : ℂ → ℕ → C(T, ℝ) := fun z n => ⟨fun y => 2 * Real.exp (-dist (u y) z) ^ n, by fun_prop⟩
  have (z : ℂ) : Tendsto (fun n => ∫ y, f z n y ∂ν) atTop (𝓝 (∫ _, 2 * 0 ∂ν)) := tendsto_integral_of_dominated_convergence (fun _ => 2)
    (fun n => (integrable_continuous ..).1) (integrable_const _) (fun n => .of_forall fun y => by simpa [f] using pow_le_one₀ (by positivity) (by simp))
    ((h z).mono fun y n => (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by simpa)).const_mul _)
  choose n hn using fun z => ((this z).eventually_le_const (u := η) (by simpa)).exists
  have o (z) : IsOpen {w : ℂ | 1 < 2 * (-dist w z).exp ^ n z} := isOpen_lt (by fun_prop) (by fun_prop)
  have k := isCompact_range u.continuous
  obtain ⟨s, c⟩ := k.elim_finite_subcover _ o fun z _ => Set.mem_iUnion.2 ⟨z, by simp⟩
  obtain ⟨ε, e, l⟩ := lebesgue_number_lemma_of_metric k (fun z : s => o z) (by rwa [Set.iUnion_subtype])
  refine ⟨ε, e, s.image fun z => f z (n z), fun x => ?_⟩
  obtain ⟨z, l⟩ := l _ ⟨x, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ z.2, fun y => by dsimp [f]; positivity, hn _, fun y d => le_of_lt (l d)⟩

variable {Ω J : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {l : Filter J} {μ : J → Measure Ω} [∀ j, IsProbabilityMeasure (μ j)]

theorem integrable_of_le {E : Type} [RCLike E] {f : Ω → E} {C : ℝ} {μ : Measure Ω} [IsFiniteMeasure μ] (h : ∀ ω, ‖f ω‖ ≤ C) : Integrable f μ :=
  .of_bound Measurable.of_discrete.aestronglyMeasurable C (.of_forall h)

omit [MeasurableSpace T] [BorelSpace T] in
theorem integrable_comp {E : Type} [RCLike E] {f : T → E} (c : Continuous f) (x : Ω → T) {μ : Measure Ω} [IsFiniteMeasure μ] :
    Integrable (fun ω => f (x ω)) μ := integrable_of_le fun _ => ContinuousMap.norm_coe_le_norm ⟨f, c⟩ _

theorem tendsto_of_dense {ι : Type} {e : ι → C(T, ℂ)} (d : (Submodule.span ℂ (.range e)).topologicalClosure = ⊤) (ν : Measure T) [IsFiniteMeasure ν]
    (x : J → Ω → T) {w : J → Ω → ℂ} {C : ℝ} (b : ∀ j ω, ‖w j ω‖ ≤ C)
    (h : ∀ i, Tendsto (fun j => ∫ ω, (e i (x j ω) - ∫ y, e i y ∂ν) * w j ω ∂μ j) l (𝓝 0)) (f : C(T, ℂ)) :
    Tendsto (fun j => ∫ ω, (f (x j ω) - ∫ y, f y ∂ν) * w j ω ∂μ j) l (𝓝 0) := by
  have le (j) (f : C(T, ℂ)) (ω) : ‖(f (x j ω) - ∫ y, f y ∂ν) * w j ω‖ ≤ (1 + ν.real .univ) * C * ‖f‖ := by
    grw [norm_mul, norm_sub_le, f.norm_coe_le_norm, norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm), b]
    linarith
  let Λ (j) : C(T, ℂ) →ₗ[ℂ] ℂ := {
    toFun f := ∫ ω, (f (x j ω) - ∫ y, f y ∂ν) * w j ω ∂μ j
    map_add' f g := by
      simp only [ContinuousMap.add_apply, integral_add (integrable_continuous f ν) (integrable_continuous g ν), add_sub_add_comm, add_mul]
      exact integral_add (integrable_of_le (le j f)) (integrable_of_le (le j g))
    map_smul' c f := by simp [integral_const_mul, ← mul_sub, mul_assoc] }
  have c : IsClosed {f | Tendsto (Λ · f) l (𝓝 0)} := (LipschitzWith.uniformEquicontinuous (Λ ·) _ fun j => AddMonoidHomClass.lipschitz_of_bound (Λ j)
    ((1 + ν.real .univ) * C) fun f => by simpa using! norm_integral_le_of_norm_le_const (μ := μ j) (.of_forall (le j f))).equicontinuous.isClosed_setOfPred_tendsto
      continuous_const
  refine closure_minimal (fun f m => ?_) c (d.ge (x := f) trivial)
  change Tendsto (Λ · f) l _
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨i, rfl⟩ := m; exact h i
  | zero => simpa using tendsto_const_nhds
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa using a.const_mul c

theorem rarely (u : C(UnitAddCircle, ℂ)) (h : ∀ z, ∀ᵐ y, u y ≠ z) {η : ℝ} (p : 0 < η) : ∃ ε > 0, ∀ {d : Type} [Fintype d]
    (x : J → Ω → UnitAddTorus d) (θ : J → Ω → UnitAddCircle), (∀ n, ∀ k ≠ 0, Tendsto (fun j => ∫ ω, fourier k (θ j ω) * mFourier n (x j ω) ∂μ j) l (𝓝 0)) →
      ∀ δ > 0, ∀ᶠ j in l, ∀ E : Set Ω, (∀ a ∈ E, ∀ b ∈ E, dist (x j a) (x j b) < δ → dist (u (θ j a)) (u (θ j b)) < ε) → (μ j).real E ≤ η := by
  obtain ⟨ε, e, s, hs⟩ := exists_bumps u h (half_pos p)
  refine ⟨ε, e, fun {d} _ x θ w δ q => ?_⟩
  have one (n) := tendsto_of_dense (μ := μ) (l := l) span_fourier_closure_eq_top volume θ (fun j ω => (mFourier n).norm_coe_le_norm (x j ω)) fun k => by
    obtain rfl | z := eq_or_ne k 0
    · simpa [Measure.real] using tendsto_const_nhds
    simpa only [integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index z one_pos), sub_zero] using w n k z
  have two (g : C(UnitAddTorus d, ℝ)) (f : C(UnitAddCircle, ℝ)) : Tendsto (fun j => ∫ ω, g (x j ω) * (f (θ j ω) - ∫ y, f y) ∂μ j) l (𝓝 0) := by
    have := tendsto_of_dense (μ := μ) (l := l) span_mFourier_closure_eq_top 0 x
      (fun j ω => ContinuousMap.norm_coe_le_norm ⟨fun z => (f z - ∫ y, (f y : ℂ) : ℂ), by fun_prop⟩ (θ j ω))
      (fun n => by simpa [mul_comm] using! one n ⟨(f ·), by fun_prop⟩) ⟨(g ·), by fun_prop⟩
    simp only [integral_zero_measure, sub_zero, ContinuousMap.coe_mk, integral_complex_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_mul] at this
    exact tendsto_ofReal_iff.1 this
  obtain ⟨t, -, fin, c⟩ := finite_cover_balls_of_compact (isCompact_univ (X := UnitAddTorus d)) (half_pos q)
  lift t to Finset (UnitAddTorus d) using fin
  obtain ⟨g, sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun i : t => ball i.1 (δ / 2)) (fun _ => isOpen_ball) (by rwa [Set.iUnion_subtype])
  have sum (y) : ∑ i, g i y = 1 := (finsum_eq_sum_of_fintype _).symm.trans (g.sum_eq_one trivial)
  filter_upwards [(tendsto_finsetSum .univ fun i _ => tendsto_finsetSum s fun f _ => (two (g i) f).abs).eventually_le_const (u := η / 2) (by simpa)] with j hj E hE
  have (i : t) : ∃ z, ∀ a ∈ E, g i (x j a) ≠ 0 → dist (u (θ j a)) (u z) < ε := by
    by_cases k : ∃ b ∈ E, g i (x j b) ≠ 0
    · obtain ⟨b, m, n⟩ := k
      exact ⟨_, fun a m' n' => hE a m' b m (by linarith [dist_triangle_right (x j a) (x j b) i, mem_ball.1 (sub i (subset_closure n)), mem_ball.1 (sub i (subset_closure n'))])⟩
    · exact ⟨0, fun a m n => (k ⟨a, m, n⟩).elim⟩
  choose z hz using this
  choose f m pos le ge using fun i => hs (z i)
  have I (i : t) (_ : i ∈ Finset.univ) : Integrable (fun ω => g i (x j ω) * (f i (θ j ω) - ∫ y, f i y)) (μ j) :=
    integrable_comp (f := fun a : _ × _ => g i a.1 * (f i a.2 - ∫ y, f i y)) (by fun_prop) fun ω => (x j ω, θ j ω)
  have := integral_mono (f := E.indicator 1) ((integrable_const _).indicator .of_discrete) ((integrable_finsetSum _ I).add (integrable_const (η / 2))) fun ω => by
    rw [Pi.add_apply, ← sub_le_iff_le_add, ← one_mul (_ - _)]
    nth_rw 1 [← sum (x j ω), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases n : g i (x j ω) = 0
    · simp [n]
    refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ (le i)) (g.nonneg ..)
    exact Set.indicator_apply_le' (fun m => ge i _ (hz i ω m n)) fun _ => pos ..
  rw [integral_indicator_one .of_discrete, integral_add' (integrable_finsetSum _ I) (integrable_const _), integral_finsetSum _ I] at this
  refine this.trans ((add_le_add (le_trans (Finset.sum_le_sum fun i _ => ?_) hj) (by simp)).trans (add_halves η).le)
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun f : C(_, ℝ) => |∫ ω, g i (x j ω) * (f (θ j ω) - ∫ y, f y) ∂μ j|) (fun _ _ => abs_nonneg _) (m i))

end SteinbergRankThree.Analysis.Phase
