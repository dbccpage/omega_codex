import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Volume
import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Oscillation

open Filter Topology MeasureTheory Set

namespace FontaineMazurTheory.Automorphy.Smoothing

variable {K : Type} [Field K] [NumberField K] {n N : ℕ} {u h : G K n}

private noncomputable def bump (N : ℕ) : G K n → ℝ := {g | HasLevel N g}.indicator fun g => max (1 - N * displacement g) 0

private theorem bump_nonneg (h : G K n) : 0 ≤ bump N h := indicator_nonneg (fun _ _ => le_max_right ..) _

private theorem bump_eq_zero (hh : h ∉ near K n N) : bump N h = 0 :=
  indicator_apply_eq_zero.2 fun l => max_eq_right (sub_nonpos.2 (le_of_not_ge fun k => hh ⟨l, k⟩))

private theorem bump_sub_le (two : 2 ≤ N) (hu : u ∈ near K n N) (h : G K n) :
    |bump N (u⁻¹ * h) - bump N h| ≤ (ball K n 4).indicator (fun _ => 4 * (N * displacement u)) h := by
  have d := displacement_nonneg u
  obtain ⟨h, rfl⟩ : ∃ y, h = u * y := ⟨u⁻¹ * h, by simp⟩
  rw [inv_mul_cancel_left]
  by_cases out : h ∉ near K n N ∧ u * h ∉ near K n N
  · rw [bump_eq_zero out.1, bump_eq_zero out.2, sub_self, abs_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  have two' := near_subset_ball (K := K) (n := n) two le_rfl
  have four := near_subset_ball (K := K) (n := n) (M := 4) two (by norm_num)
  obtain ⟨l, b, b'⟩ : HasLevel N h ∧ h ∈ ball K n 4 ∧ u * h ∈ ball K n 4 := by
    rcases or_iff_not_and_not.2 out with k | k
    · exact ⟨k.1, four k, mul_mem_ball (two' hu) (two' k)⟩
    · exact ⟨by simpa using hu.1.symm.mul k.1, by simpa using mul_mem_ball (inv_mem_ball (two' hu)) (two' k), four k⟩
  rw [indicator_of_mem b', bump, indicator_of_mem (by exact l), indicator_of_mem (by exact hu.1.mul l)]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  have step : archNorm ((u.val - 1) * h.val) ≤ displacement u * 4 := archNorm_mul_le_of_le le_rfl b.1.2
  have h₁ := archNorm_add_le (h.val - 1) ((u.val - 1) * h.val)
  have h₂ := archNorm_add_le ((u * h).val - 1) (-((u.val - 1) * h.val))
  have e : h.val - 1 + (u.val - 1) * h.val = (u * h).val - 1 := by rw [sub_mul, one_mul, Units.val_mul]; abel
  rw [e] at h₁
  rw [archNorm_neg, ← eq_add_neg_of_add_eq e] at h₂
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, Nat.abs_cast, mul_left_comm]
  gcongr
  unfold displacement at *
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable (K n)

attribute [local instance high] instSFiniteOfSigmaFinite IsFiniteMeasure.toSigmaFinite

private theorem exists_step : ∃ c > 0, ∀ᶠ N : ℕ in atTop, ∃ σ : Measure (G K n), IsProbabilityMeasure σ ∧
    (∀ᵐ u ∂σ, u ∈ near K n N) ∧ ∀ Y m M F, 0 < Y → N ^ c ∣ Y → Measurable F → HasOscillation Y m M F →
      HasOscillation (Y * 4 ^ 2) (m + 1) M fun g => ∫ u, F (g * u) ∂σ := by
  let μ : Measure (G K n) := .haar
  obtain ⟨c, low⟩ := Volume.exists_bounds μ
  refine ⟨2 * c + 2, by omega, ?_⟩
  filter_upwards [(tendsto_pow_atTop (α := ℕ) two_ne_zero).eventually low, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (μ.real (ball K n 4))] with N low two up
  have pos : 0 < N := by omega
  have two' : (2 : ℝ) ≤ N := mod_cast two
  have compact := isCompact_ball (K := K) (n := n) four_pos
  have cont : Continuous (bump N : G K n → ℝ) := (isClopen_hasLevel pos).continuous_indicator (by fun_prop)
  have int : Integrable (bump N) μ := cont.integrable_of_hasCompactSupport
    (.intro compact fun _ h => bump_eq_zero fun k => h (near_subset_ball two (by norm_num) k))
  obtain ⟨I, hI⟩ : ∃ I, ∫ h, bump N h ∂μ = I := ⟨_, rfl⟩
  have large : 1 / 2 * ((N : ℝ) ^ (2 * c))⁻¹ ≤ I := by
    grw [pow_mul, ← Nat.cast_pow, low.1, ← hI, ← mul_meas_ge_le_integral_of_nonneg (.of_forall bump_nonneg) int (1 / 2)]
    refine mul_le_mul_of_nonneg_left (measureReal_mono (fun h hh => ?_) (int.measure_ge_lt_top one_half_pos).ne) one_half_pos.le
    rw [mem_setOf_eq, bump, indicator_of_mem (by exact hh.1.of_dvd (dvd_pow_self _ two_ne_zero))]
    have := hh.2
    push_cast at this
    exact le_max_of_le_left (by nlinarith [HasOscillation.step_nonneg N h])
  have I0 : 0 < I := lt_of_lt_of_le (by positivity) large
  have nonneg (h : G K n) : 0 ≤ bump N h / I := div_nonneg (bump_nonneg h) I0.le
  have meas := (cont.div_const I).measurable.ennreal_ofReal
  have prob : IsProbabilityMeasure (μ.withDensity fun h => .ofReal (bump N h / I)) := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (int.div_const I)
      (.of_forall nonneg), integral_div, hI, div_self I0.ne', ENNReal.ofReal_one]⟩
  refine ⟨_, prob, (ae_withDensity_iff meas).2 (.of_forall fun h ne => by_contra fun k => by simp [bump_eq_zero k] at ne),
    fun Y m M F hY dvd mF osc => ⟨fun g => ?_, fun u hu => ?_⟩⟩
  · exact (norm_integral_le_of_norm_le_const (.of_forall fun _ => osc.norm_le _)).trans (by simp)
  have le := bump_sub_le two (near_anti (((dvd_pow_self N (by omega)).trans dvd).mul_right _) (by positivity) hu)
  have int' {f : G K n → ℝ} (hf : Integrable f μ) (g) : Integrable (fun h => (f h / I : ℝ) * F (g * h)) μ :=
    (hf.div_const I).ofReal.mul_bdd (mF.comp (measurable_const_mul g)).aestronglyMeasurable (.of_forall fun _ => osc.norm_le _)
  have diff := (int.comp_mul_left u⁻¹).sub' int
  have hM := osc.nonneg
  have d := displacement_nonneg u
  refine (HasOscillation.integral (.of_forall fun h => ?_) ((((integrable_indicator_iff compact.measurableSet).2
    (integrableOn_const (C := 4 * (N * displacement u)) compact.measure_ne_top)).div_const I).mul_const M)
    fun g => (int' diff g).1).congr (fun g => ?_) ?_
  · by_cases hh : h ∈ ball K n 4
    · exact ((osc.right hh).const_mul _).mono (by grw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos I0, le])
    · have := le h
      rw [indicator_of_notMem hh] at this ⊢
      simpa [abs_nonpos_iff.1 this] using HasOscillation.const (c := 0) (M := 0) (by simp)
  · simp only [integral_withDensity_eq_integral_toReal_smul meas (.of_forall fun _ => ENNReal.ofReal_lt_top),
      ENNReal.toReal_ofReal (nonneg _), Complex.real_smul, sub_div, Complex.ofReal_sub, sub_mul]
    rw [integral_sub (int' (int.comp_mul_left u⁻¹) g) (int' int g), ← integral_mul_left_eq_self _ u]
    simp only [inv_mul_cancel_left, mul_assoc]
  · rw [integral_mul_const, integral_div, integral_indicator_const _ compact.measurableSet, smul_eq_mul]
    grw [up, ← large, ← Nat.le_of_dvd hY dvd]
    have : 0 ≤ (N : ℝ) ^ (2 * c + 2) * displacement u * M := by positivity
    push_cast
    rw [div_eq_mul_inv, mul_inv, inv_inv]
    linear_combination 8 * this

theorem exists_measure : ∃ c > 0, ∀ m, ∀ᶠ N : ℕ in divisible, ∃ σ : Measure (G K n), IsProbabilityMeasure σ ∧
    (∀ᵐ u ∂σ, u ∈ near K n N) ∧ ∀ (F : G K n → ℂ) M, Measurable F → (∀ g, ‖F g‖ ≤ M) →
      HasOscillation (N ^ c) m M fun g => ∫ u, F (g * u) ∂σ := by
  obtain ⟨c, -, step⟩ := exists_step K n
  suffices ∀ m, ∃ A > 0, ∀ᶠ N : ℕ in atTop, ∃ σ : Measure (G K n), IsProbabilityMeasure σ ∧
      (∀ᵐ u ∂σ, u ∈ near K n N) ∧ ∀ (F : G K n → ℂ) M, Measurable F → (∀ g, ‖F g‖ ≤ M) →
        HasOscillation (N ^ c * A) m M fun g => ∫ u, F (g * u) ∂σ by
    refine ⟨c + 1, by omega, fun m => ?_⟩
    obtain ⟨A, hA, h⟩ := this m
    filter_upwards [divisible_le_atTop h, eventually_dvd hA, eventually_ge_nat 1]
    exact fun N ⟨σ, p, s, h⟩ d one => ⟨σ, p, s, fun F M mF le => (h F M mF le).of_dvd (mul_dvd_mul_left _ d) (by positivity)⟩
  have : MeasurableSingletonClass (G K n) := ⟨fun _ => isClosed_singleton.measurableSet⟩
  intro m
  induction m with
  | zero => exact ⟨1, one_pos, .of_forall fun N => ⟨.dirac 1, inferInstance, by simpa using one_mem_near N,
      fun F M _ le g => by simpa using le g⟩⟩
  | succ m ih =>
    obtain ⟨A, hA, ih⟩ := ih
    refine ⟨3 ^ c * A * 4 ^ 2, by positivity, ?_⟩
    filter_upwards [(tendsto_id.atTop_mul_const' (three_pos (α := ℕ))).eventually (step.and ih), eventually_gt_atTop 0]
    dsimp only [id]
    rintro N ⟨⟨σ, _, sσ, step⟩, τ, _, sτ, ih⟩ pos
    refine ⟨σ.mconv τ, inferInstance, (ae_map_iff measurable_mul.aemeasurable (isClosed_near pos).measurableSet).2 ?_,
      fun F M mF le => ?_⟩
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae sσ, Measure.quasiMeasurePreserving_snd.ae sτ] with p h h'
      exact mul_mem_near h h' pos le_rfl
    rw [← mul_assoc, ← mul_assoc, ← mul_pow]
    refine (step _ m M _ (by positivity) (dvd_mul_right ..)
      (mF.comp measurable_mul).stronglyMeasurable.integral_prod_right'.measurable (ih F M mF le)).congr (fun g => ?_) le_rfl
    rw [integral_mconv (f := fun u => F (g * u))
      (.of_bound (mF.comp (measurable_const_mul g)).aestronglyMeasurable M (.of_forall fun _ => le _))]
    simp only [Function.comp_apply, mul_assoc]

end FontaineMazurTheory.Automorphy.Smoothing
