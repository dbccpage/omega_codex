import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.TestVectors.EulerUnramifiedComputation

noncomputable section
namespace Automorphic.Rankin
open NumberField Topology ComplexConjugate GaussianFoundations.Ideles RankTwoForms.Statement
open Filter hiding map map_mul map_inv map_one map_add map_smul map_zero map_sub map_neg
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open Vectors (Fn W IsVector rightBy)
open Tate (psi different tr)
open scoped Classical
open scoped FourierTransform ENNReal
variable {F : Type} [Field F] [NumberField F]

theorem exists_dual_bump {U : Set (mixedSpace F)} (u : U ∈ 𝓝 0) : ∃ (μ : mixedSpace F → ℂ) (β : mixedSpace F → ℝ), Continuous μ ∧
    (∀ n : ℕ, Integrable fun x => ‖x‖ ^ n * ‖μ x‖) ∧ (∀ η, ∫ x, μ x * 𝐞 (tr (η * x)) = β η) ∧ (∀ η, 0 ≤ β η) ∧ (∀ η, β η ≠ 0 → η ∈ U) ∧ β =ᶠ[𝓝 0] 1 := by
  obtain ⟨r, p, u⟩ := Metric.mem_nhds_iff.1 u
  let β : ContDiffBump (0 : mixedSpace F) := ⟨r / 2, r, half_pos p, half_lt_self p⟩
  have b : Tate.Bruhat₁ (Tate.basic fun η => (β η : ℂ)) :=
    Tate.bruhat_basic ((β.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp β.contDiff))
  obtain ⟨μ, e⟩ : ∃ μ, Tate.transform₁ (Tate.basic fun η => (β η : ℂ)) = fun ξ => Tate.basic μ ((different F).1 * ξ) := ⟨_, funext (Tate.transform₁_basic _)⟩
  have c := b.fourier
  have i := b.inversion
  rw [e] at c i
  have v (η) : Tate.basic μ ((different F).1 * withArch η 0) = μ η := by simp [Tate.basic, mem_integral]
  have m : Continuous μ := (c.continuous.comp (continuous_withArch continuous_id continuous_const)).congr v
  refine ⟨fun x => (inorm (different F) : ℂ)⁻¹ * (covol F : ℂ)⁻¹ * μ x, β, by fun_prop, fun n => ?_, fun η => ?_, β.nonneg',
    fun η n => u (β.support_eq.le n), β.eventuallyEq_one⟩
  · simp only [norm_mul _ (μ _), mul_left_comm (_ ^ n)]
    obtain ⟨C, l⟩ := c.decay (Module.finrank ℝ (mixedSpace F) + 1 + n)
    refine .const_mul (((integrable_one_add_norm (r := (Module.finrank ℝ (mixedSpace F) + 1 : ℕ)) (mod_cast lt_add_one _)).const_mul C).mono'
      (by fun_prop) (.of_forall fun x => ?_)) _
    have := l fun _ => withArch x 0
    simp only [v, arch_withArch, pi_norm_const] at this
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, le_mul_inv_iff₀' (by positivity), Real.norm_of_nonneg (by positivity)]
    grw [← this, pow_add _ _ n, mul_assoc]; gcongr; simp
  simp only [mul_assoc, integral_const_mul]
  have := i (withArch (-η) 0)
  rw [Tate.transform₁_dilate, Tate.transform₁_basic, Units.mul_inv_cancel_left] at this
  simpa [Tate.basic, mem_integral] using this

theorem exists_le_volume {U : Set (Idele F)} (u : U ∈ 𝓝 1) {Q : Set (Adele F)} (q : Q ∈ 𝓝 0) : ∃ D ≥ (0 : ℝ), ∀ m : Idele F, m⁻¹.1 ∈ cube F 1 →
    ∀ B, (∀ z ∈ U, m.1 * (z.1 - 1) ∈ Q → z ∈ B) → volume B ≠ ⊤ → 1 ≤ D * inorm m * volume.real B := by
  have : ∀ᶠ p : (Idele F × Adele F) × Idele F × Adele F in 𝓝 ((1, 0), 1, 0), p.1.1⁻¹ * p.2.1 ∈ U ∧ p.1.1⁻¹.1 * (p.1.2 - p.2.2) ∈ Q ∧
      1 - p.1.1.1 ∈ cube F 1 ∧ p.1.2 ∈ cube F 1 := by
    refine .and ?_ (.and ?_ (.and ?_ ?_)) <;> refine Tendsto.eventually_mem (Continuous.tendsto (by fun_prop) _) ?_ <;> simp [u, q, cube_mem_nhds]
  rw [nhds_prod_eq] at this
  obtain ⟨⟨V, P⟩, ⟨⟨v, cv⟩, p, cp⟩, h⟩ := ((compact_basis_nhds (1 : Idele F)).prod_nhds (compact_basis_nhds (0 : Adele F))).prod_self.eventually_iff.1 this
  replace h (z x z' x') (a b c d) := @h ((z, x), z', x') ⟨⟨a, b⟩, c, d⟩
  dsimp only at h v cv p cp
  have pv : 0 < volume.real V := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ v).ne' cv.measure_ne_top
  have pp : 0 < volume.real P := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ p).ne' cp.measure_ne_top
  refine ⟨volume.real (cube F (1 + 1)) / (volume.real P * volume.real V), by positivity, fun m i B l t => ?_⟩
  have M : MeasurableSet {p : Idele F × Adele F | p.1 ∈ V ∧ m.1 * (p.2 - p.1.1) ∈ P} :=
    ((cv.isClosed.preimage continuous_fst).inter (cp.isClosed.preimage (by fun_prop))).measurableSet
  have := inorm_pos m
  suffices .ofReal (inorm m)⁻¹ * volume P * volume V ≤ volume B * volume ((· + -1) ⁻¹' cube F (1 + 1)) by
    rw [measure_preimage_add_right] at this
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top t isCompact_cube.measure_ne_top) this
    simp only [ENNReal.toReal_mul, ← measureReal_def] at this
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    field_simp at this ⊢; linarith
  rw [← lintegral_indicator_const cv.measurableSet, ← lintegral_indicator_const (isCompact_cube.measurableSet.preimage (measurable_add_const _))]
  refine (lintegral_mono (Set.indicator_le fun z a => ?_)).trans
    (((Measure.prod_apply (μ := volume) (ν := volume) M).symm.trans (Measure.prod_apply_symm M)).trans_le (lintegral_mono fun x => ?_))
  · rw [← smul_eq_mul, ← Measure.smul_apply, ← Tate.map_idele_mul, Measure.map_apply (by fun_prop) cp.measurableSet, ← measure_preimage_add_right _ (-z.1)]
    exact measure_mono fun x b => ⟨a, by rwa [sub_eq_add_neg]⟩
  change volume {z | z ∈ V ∧ m.1 * (x - z.1) ∈ P} ≤ _
  obtain e | ⟨z, a, b⟩ := {z | z ∈ V ∧ m.1 * (x - z.1) ∈ P}.eq_empty_or_nonempty
  · simp [e]
  rw [Set.indicator_of_mem, ← measure_preimage_mul _ z⁻¹ B]
  · refine measure_mono fun z' c => ?_
    obtain ⟨c, d, -⟩ := h _ _ _ _ a b c.1 c.2
    refine l _ c ?_
    convert d using 1; rw [Units.val_mul]; linear_combination m.1 * z.inv_mul
  obtain ⟨-, -, c, d⟩ := h _ _ _ _ a b a b
  have := mul_mem_small (small_one.ge i) d
  rw [Units.inv_mul_cancel_left, small_one, one_mul] at this
  simpa [← sub_eq_add_neg] using sub_mem_cube this c

variable {χ : Class F →ₜ* Circle} {ρ : Idele F → ℝ} {s : ℂ} (b : ∀ z, ρ z ≠ 0 → |pos (z : Class F)| ≤ 1)
include b

theorem integrable_weight (i : Integrable fun z => ρ z * power χ s z) (p : ∀ z, 0 ≤ ρ z) : Integrable ρ := by
  have c : Continuous fun z : Idele F => pos (z : Class F) := continuous_pos.comp QuotientGroup.continuous_mk
  refine (i.norm.mul_bdd (g := fun z : Idele F => Real.exp (min |s.re| (s.re * pos (z : Class F)))) (c := Real.exp |s.re|) (by fun_prop)
    (.of_forall (by simp))).congr (.of_forall fun z => ?_)
  by_cases n : ρ z = 0
  · simp [n]
  have : s.re * pos (z : Class F) ≤ |s.re| := (le_abs_self _).trans (by grw [abs_mul, b z n, mul_one])
  simp [norm_power, this, mul_assoc, ← Real.exp_add, p]

theorem differentiable_weight (i : Integrable ρ) : Differentiable ℂ fun s => ∫ z, ρ z * power χ s z := fun s => by
  have c : Continuous fun z : Idele F => pos (z : Class F) := continuous_pos.comp QuotientGroup.continuous_mk
  have m (s) : AEStronglyMeasurable fun z : Idele F => ρ z * power χ s z :=
    i.ofReal.1.mul ((continuous_power χ s).comp QuotientGroup.continuous_mk).aestronglyMeasurable
  have l (z : Idele F) (t) (h : t ∈ Metric.closedBall s 1) : ‖ρ z * power χ t z‖ ≤ ‖ρ z‖ * Real.exp (‖s‖ + 1) := by
    by_cases n : ρ z = 0
    · simp [n]
    grw [norm_mul, norm_power, le_abs_self (-t.re * _), abs_mul, b z n, abs_neg, Complex.abs_re_le_norm, norm_le_of_mem_closedBall h]; simp
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun s (z : Idele F) => ρ z * power χ s z * -pos (z : Class F))
    (Metric.closedBall_mem_nhds s one_pos) (.of_forall m) ((i.norm.mul_const _).mono' (m s) (.of_forall fun z => l z s (by simp)))
    ((m s).mul (by fun_prop)) (.of_forall fun z t h => le_trans ?_ (l z t h)) (i.norm.mul_const _) (.of_forall fun z t _ => ?_)).2.differentiableAt
  · by_cases n : ρ z = 0
    · simp [n]
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using b z n)
  exact ((((hasDerivAt_neg' t).mul_const (pos (z : Class F) : ℂ)).cexp.const_mul (χ z : ℂ)).const_mul (ρ z : ℂ)).congr_deriv (by rw [power_apply]; ring)

omit b in
theorem integral_weight_le (i : Integrable ρ) (p : ∀ z, 0 ≤ ρ z) (b : ∀ z, ρ z ≠ 0 → ‖power χ s z - 1‖ ≤ 1 / 8) :
    ∫ z, ρ z ≤ 2 * ‖∫ z, ρ z * power χ s z‖ := by
  have l : ∀ᵐ z : Idele F, ‖ρ z * (power χ s z - 1)‖ ≤ ρ z * (1 / 8) := .of_forall fun z => by
    by_cases n : ρ z = 0
    · simp [n]
    exact norm_mul_le_of_le (Complex.norm_of_nonneg (p z)).le (b z n)
  have j : Integrable fun z : Idele F => ρ z * (power χ s z - 1) := (i.mul_const _).mono'
    (i.ofReal.1.mul (((continuous_power χ s).comp QuotientGroup.continuous_mk).sub continuous_const).aestronglyMeasurable) l
  have a := norm_integral_le_of_norm_le (i.mul_const _) l
  have e : ∫ z, ρ z * power χ s z = (∫ z, ρ z : ℝ) + ∫ z, ρ z * (power χ s z - 1) := by
    rw [← integral_complex_ofReal, ← integral_add (f := fun z => (ρ z : ℂ)) i.ofReal j]; simp only [mul_sub_one, add_sub_cancel]
  have z : 0 ≤ ∫ z, ρ z := integral_nonneg p
  have := norm_le_add_norm_add ((∫ z, ρ z : ℝ) : ℂ) (∫ z, ρ z * (power χ s z - 1))
  rw [← e, Complex.norm_of_nonneg z] at this
  rw [integral_mul_const] at a; linarith

end Automorphic.Rankin
