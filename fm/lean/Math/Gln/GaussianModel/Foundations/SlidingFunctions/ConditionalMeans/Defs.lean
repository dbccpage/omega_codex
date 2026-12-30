import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open Filter Topology MeasureTheory Set Means CompactlySupported
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {ξ : ℕ → ℝ}

namespace Means

theorem exists_dense (Z : Flow) : ∃ S : Set C_c(Z, ℝ), S.Countable ∧ ∀ g : C_c(Z, ℝ), ∀ ε > 0, ∃ f ∈ S, ∫ ζ, |g ζ - f ζ| < ε := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  let j (g : C_c(Z, ℝ)) := (g.integrable (μ := volume)).toL1
  obtain ⟨S, c, s, d⟩ := TopologicalSpace.exists_countable_dense_subset (range j)
  refine ⟨_, c.image j.invFun, fun g ε e => ?_⟩
  obtain ⟨f, m, l⟩ := Metric.mem_closure_iff.1 (d (mem_range_self g)) ε e
  refine ⟨_, mem_image_of_mem _ m, ?_⟩
  rw [← Function.invFun_eq (s m), dist_eq_norm] at l
  generalize j.invFun f = f at l ⊢
  simpa only [j, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm, Pi.sub_apply, Real.norm_eq_abs] using l

variable {ψ : ℕ → Z → ℝ} {U : Ultrafilter ℕ}

theorem exists_measure (r : Tendsto ξ U atTop) (m : ∀ i, Measurable (ψ i)) (b : ∀ i θ, ψ i θ ∈ Icc 0 1) : ∃ μ : Measure Z, μ.Regular ∧
    ∀ g : C_c(Z, ℝ), Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) U (𝓝 (∫ ζ, g ζ ∂μ)) := by
  choose B w using fun g : C_c(Z, ℝ) => exists_within (g := g) g.continuous g.hasCompactSupport
  have b' (i θ) : |ψ i θ| ≤ 1 := (abs_of_nonneg (b i θ).1).trans_le (b i θ).2
  have int (i) (g : C_c(Z, ℝ)) := (w g).integrable_mul T (z := Z.real (ξ i)) (m i) (.of_forall fun _ => b' i _)
  have (g : C_c(Z, ℝ)) : ∃ a, Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) U (𝓝 a) := by
    refine ((isCompact_closedBall (0 : ℝ) ((∫ ζ, |g ζ|) + 1)).ultrafilter_le_nhds' (U.map _) ?_).imp fun _ => And.right
    refine (r.eventually (((w g).abs.tendsto_of_continuous T g.continuous.abs).eventually_le_const (lt_add_one _))).mono fun i l => ?_
    exact mem_closedBall_zero_iff.2 (((w g).abs_integral_le T (.of_forall fun _ => b' i _)).trans (by rwa [one_mul]))
  choose Λ t using this
  let Λ' : C_c(Z, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λ
      map_add' f g := tendsto_nhds_unique (t _) (by simpa [mul_add, integral_add (int _ f) (int _ g)] using (t f).add (t g))
      map_smul' a g := tendsto_nhds_unique (t _) (by simpa [mul_left_comm _ a, integral_const_mul] using (t g).const_mul a)
      monotone' f g l := le_of_tendsto_of_tendsto' (t f) (t g) fun i =>
        integral_mono (int i f) (int i g) fun ω => mul_le_mul_of_nonneg_left (l _) (b i _).1 }
  exact ⟨RealRMK.rieszMeasure Λ', inferInstance, fun g => RealRMK.integral_rieszMeasure Λ' g ▸ t g⟩

theorem exists_density (r : Tendsto ξ U atTop) (m : ∀ i, Measurable (ψ i)) (b : ∀ i θ, ψ i θ ∈ Icc 0 1) : ∃ φ : Z → ℝ, Measurable φ ∧ (∀ ζ, |φ ζ| ≤ 1) ∧
    ∀ g : C_c(Z, ℝ), Tendsto (fun i => ∫ ω, ψ i (T.θ ω) * g (T.θ ω * (Z.real (ξ i))⁻¹) ∂weights D) U (𝓝 (∫ ζ, φ ζ * g ζ)) := by
  obtain ⟨μ, _, t⟩ := exists_measure T r m b
  obtain ⟨ν, _, t'⟩ := exists_measure T r (fun i => (m i).const_sub 1) fun i θ => Icc.one_sub_mem (b i θ)
  have : IsFiniteMeasureOnCompacts (μ + ν) := ⟨fun K k => by simp [k.measure_lt_top]⟩
  have e : μ + ν = volume := Measure.ext_of_integral_eq_on_compactlySupported fun g => by
    obtain ⟨B, w⟩ := exists_within (g := g) g.continuous g.hasCompactSupport
    rw [integral_add_measure g.integrable g.integrable]
    refine tendsto_nhds_unique ((t g).add (t' g)) (((w.tendsto_of_continuous T g.continuous).comp r).congr fun i => ?_)
    simp [sub_mul, integral_sub (w.integrable_comp T _) (w.integrable_mul T (m i) (.of_forall fun _ => (abs_of_nonneg (b i _).1).trans_le (b i _).2))]
  have l : μ ≤ volume := e ▸ Measure.le_add_right le_rfl
  refine ⟨fun ζ => min (μ.rnDeriv volume ζ).toReal 1, by fun_prop, fun ζ => by rw [abs_of_nonneg (by positivity)]; simp, fun g => ?_⟩
  convert t g using 2
  rw [← integral_toReal_rnDeriv_mul l.absolutelyContinuous]
  exact integral_congr_ae ((Measure.rnDeriv_le_one_of_le l).mono fun ζ h => congrArg (· * g ζ) (min_eq_left (ENNReal.toReal_mono ENNReal.one_ne_top h)))

theorem exists_of_mem {J : Type*} [Countable J] {ψ : J → ℕ → Z → ℝ} (r : Tendsto ξ atTop atTop) (m : ∀ j i, Measurable (ψ j i))
    (b : ∀ j i θ, ψ j i θ ∈ Icc 0 1) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, ∃ φ, T.HasMean (fun i => ξ (k i)) (fun i => ψ j (k i)) φ := by
  choose φ mφ bφ t using fun j => exists_density T (r.mono_left (Ultrafilter.of_le _)) (m j) (b j)
  obtain ⟨S, c, d⟩ := exists_dense Z
  have := c.to_subtype
  obtain ⟨k, s, t⟩ := ((tendsto_pi_nhds.2 fun x : J × S => t x.1 x.2).mapClusterPt.mono (Ultrafilter.of_le _)).tendsto_subseq
  have b' (j i θ) : |ψ j i θ| ≤ 1 := (abs_of_nonneg (b j i θ).1).trans_le (b j i θ).2
  replace r := r.comp s.tendsto_atTop
  refine ⟨k, s, fun j => ?_⟩
  have lb : IsLocallyBounded (φ j) := fun _ => ⟨1, fun ζ _ => bφ j ζ⟩
  refine ⟨φ j, r, fun _ => m _ _, fun _ => ⟨1, by simp [b']⟩, mφ j, lb, fun g c K => tendsto_of_abs 3 fun ε e => ?_⟩
  obtain ⟨f, mf, (l : ∫ ζ, |g ζ - f ζ| < ε)⟩ := d ⟨⟨g, c⟩, K⟩ ε e
  obtain ⟨B, w⟩ := exists_within c K
  obtain ⟨B', w'⟩ := exists_within (g := f) f.continuous f.hasCompactSupport
  have d := (w.mono (le_max_left B B')).sub (w'.mono (le_max_right B B'))
  have h₁ : ‖∫ ζ, φ j ζ * (g ζ - f ζ)‖ ≤ _ := norm_integral_le_of_norm_le d.abs.integrable
    (.of_forall fun ζ => (norm_mul ..).trans_le (mul_le_of_le_one_left (abs_nonneg _) (bφ j ζ)))
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 t (j, ⟨f, mf⟩)) ε e,
    r.eventually ((d.abs.tendsto_of_continuous T (c.sub f.continuous).abs).eventually_le_const l)] with i h₂ h₃
  have h₄ := d.abs_integral_le T (z := Z.real (ξ (k i))) (.of_forall fun _ => b' j (k i) _)
  simp only [mul_sub, Function.comp] at h₁ h₂ h₃ h₄
  rw [integral_sub (w.mul (mφ j) lb).integrable (w'.mul (mφ j) lb).integrable, Real.norm_eq_abs] at h₁
  rw [integral_sub (w.integrable_mul T (m _ _) (.of_forall fun _ => b' ..)) (w'.integrable_mul T (m _ _) (.of_forall fun _ => b' ..))] at h₄
  rw [abs_le] at h₁ h₄ ⊢
  constructor <;> linarith [abs_lt.1 h₂]

end Means

theorem Tower.exists_hasMeans {J : Type*} [Countable J] {ψ : J → ℕ → Z → ℝ} (r : Tendsto ξ atTop atTop) (m : ∀ j i, Measurable (ψ j i))
    (b : ∀ j B, ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → |ψ j i (T.θ ω)| ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ j, ∃ φ, T.HasMean (fun i => ξ (k i)) (fun i => ψ j (k i)) φ := by
  choose C b using b
  let V (j) (n : ℤ) := |C j (|(n : ℝ)| + 1)| + 1
  let W (j) (ζ : Z) := V j ⌊Z.pos ζ⌋
  have mW (j) : Measurable (W j) := (measurable_of_countable (V j)).comp Z.measurable_pos.floor
  obtain ⟨k, s, h⟩ := exists_of_mem T (ψ := fun j i θ => min 1 (max 0 ((ψ j i θ / W j (θ * (Z.real (ξ i))⁻¹) + 1) / 2))) r
    (fun j i => measurable_const.min (measurable_const.max ((((m j i).div ((mW j).comp (measurable_mul_const _))).add_const 1).div_const 2))) (by simp)
  refine ⟨k, s, fun j => ?_⟩
  obtain ⟨φ, h⟩ := h j
  refine ⟨_, (((h.const_mul 2).sub (T.hasMean_const h.1 1)).mul (mW j) (fun B => ?_) ?_).congr (fun _ => m _ _) fun B => ?_⟩
  · obtain ⟨K, l⟩ := ((finite_Icc ⌊-B⌋ ⌊B⌋).image (‖V j ·‖)).bddAbove
    exact ⟨K, fun ζ m => l ⟨_, ⟨Int.floor_mono (abs_le.1 m).1, Int.floor_mono (abs_le.1 m).2⟩, rfl⟩⟩
  · filter_upwards [ae_all_iff.2 fun n : ℤ => ae_pos_ne Z n] with ζ n
    refine EventuallyEq.continuousAt (y := W j ζ) ?_
    filter_upwards [Z.continuous_pos.continuousAt (Ico_mem_nhds ((Int.floor_le _).lt_of_ne' (n _)) (Int.lt_floor_add_one _))] with x m
    exact congrArg (V j) (Int.floor_eq_iff.2 m)
  filter_upwards [s.tendsto_atTop.eventually ((finite_Icc ⌊-B⌋ ⌊B⌋).eventually_all.2 fun n _ => b j (|(n : ℝ)| + 1))] with i u
  filter_upwards [(finite_Icc _ _).eventually_all.2 u] with ω u m
  have l : |ψ j (k i) (T.θ ω) / W j (T.θ ω * (Z.real (ξ (k i)))⁻¹)| ≤ 1 := by
    simp only [W, V, pos_div, Z.pos_real, abs_div]
    refine div_le_one_of_le₀ ((u _ ⟨Int.floor_mono (abs_le.1 m).1, Int.floor_mono (abs_le.1 m).2⟩ ?_).trans ?_) (abs_nonneg _)
    · generalize Real.log ω.1 - _ = x
      exact abs_le.2 ⟨by linarith [Int.floor_le x, neg_abs_le (⌊x⌋ : ℝ)], by linarith [Int.lt_floor_add_one x, le_abs_self (⌊x⌋ : ℝ)]⟩
    · exact (le_abs_self _).trans ((lt_add_one _).le.trans (le_abs_self _))
  have p (ζ) : W j ζ ≠ 0 := by positivity
  rw [max_eq_right (by linarith [abs_le.1 l]), min_eq_right (by linarith [abs_le.1 l]), mul_div_cancel₀ _ two_ne_zero]
  simp [p]

theorem Tower.exists_hasMean {ψ : ℕ → Z → ℝ} (r : Tendsto ξ atTop atTop) (m : ∀ i, Measurable (ψ i))
    (b : ∀ B, ∃ C, ∀ᶠ i in atTop, ∀ᵐ ω ∂weights D, |Real.log ω.1 - ξ i| ≤ B → |ψ i (T.θ ω)| ≤ C) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ φ, T.HasMean (fun i => ξ (k i)) (fun i => ψ (k i)) φ := by
  simpa using T.exists_hasMeans (J := Unit) r (fun _ => m) fun _ => b

end GaussianFoundations.SlidingFunctions
