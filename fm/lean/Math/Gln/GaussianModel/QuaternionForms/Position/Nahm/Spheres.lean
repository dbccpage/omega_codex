import Mathlib

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory
open scoped ContDiff CompactlySupported

class Layered (C : Type) [TopologicalSpace C] [MeasurableSpace C] where
  level : C → ℝ
  continuous_level : Continuous level
  isCompact_level {K : Set ℝ} : IsCompact K → IsCompact (level ⁻¹' K)
  law : ℝ → Measure C
  [prob (τ : ℝ) : IsProbabilityMeasure (law τ)]
  ae_level (τ : ℝ) : ∀ᵐ a ∂law τ, level a = τ
  mem_support (a : C) : a ∈ (law (level a)).support
  continuous_law {f : C → ℝ} : Continuous f → Continuous fun τ => ∫ a, f a ∂law τ
  [t2 : T2Space C]
  [borel : BorelSpace C]

export Layered (level continuous_level isCompact_level law ae_level)
attribute [instance] Layered.prob
attribute [scoped instance 40] Layered.t2 Layered.borel
attribute [fun_prop] continuous_level

structure Cutoff (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ

section
variable {χ : ℝ → ℝ}

theorem smooth_deriv (h : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 h).2
theorem smooth_hasDerivAt (h : ContDiff ℝ ∞ χ) (τ) : HasDerivAt χ (deriv χ τ) τ := ((contDiff_infty_iff_deriv.1 h).1 τ).hasDerivAt
theorem Cutoff.continuous (h : Cutoff χ) : Continuous χ := h.smooth.continuous
theorem Cutoff.integrable (h : Cutoff χ) : Integrable χ := h.continuous.integrable_of_hasCompactSupport h.compact
protected theorem Cutoff.deriv (h : Cutoff χ) : Cutoff (deriv χ) := ⟨smooth_deriv h.smooth, h.compact.deriv⟩
theorem Cutoff.mul {α : ℝ → ℝ} (h : Cutoff χ) (k : ContDiff ℝ ∞ α) : Cutoff fun τ => χ τ * α τ := ⟨h.smooth.mul k, h.compact.mul_right⟩

theorem exists_cutoff {N : Set ℝ} {τ : ℝ} (h : N ∈ 𝓝 τ) : ∃ χ, Cutoff χ ∧ tsupport χ ⊆ N ∧ (∀ x, 0 ≤ χ x) ∧ 0 < χ τ ∧ ∫ x, χ x = 1 := by
  obtain ⟨ε, p, s⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  let b : ContDiffBump τ := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, by rwa [b.tsupport_normed_eq], b.nonneg_normed, ?_, b.integral_normed⟩
  exact (b.nonneg_normed _).lt_of_ne' (show τ ∈ support (b.normed volume) by rw [b.support_normed_eq]; exact Metric.mem_ball_self p)

theorem Cutoff.primitive (h : Cutoff χ) (z : ∫ x, χ x = 0) {N : Set ℝ} (o : N.OrdConnected) (s : tsupport χ ⊆ N) :
    ∃ ψ, Cutoff ψ ∧ tsupport ψ ⊆ N ∧ deriv ψ = χ ∧ ∀ τ, ψ τ = ∫ x in Iic τ, χ x := by
  set ψ := fun τ => ∫ x in Iic τ, χ x
  have d (τ) : HasDerivAt ψ (χ τ) τ := by
    convert (h.continuous.integral_hasStrictDerivAt 0 τ).hasDerivAt.add_const (ψ 0) using 2 with x
    rw [← intervalIntegral.integral_Iic_sub_Iic h.integrable.integrableOn h.integrable.integrableOn]; simp [ψ]
  have e : deriv ψ = χ := funext fun τ => (d τ).deriv
  obtain ⟨K, c, n, k⟩ : ∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ τ ∉ K, (∀ x ∈ Iic τ, χ x = 0) ∨ ∀ x ∉ Iic τ, χ x = 0 := by
    rcases (tsupport χ).eq_empty_or_nonempty with n | n
    · exact ⟨∅, isCompact_empty, by simp, by simp [tsupport_eq_empty_iff.1 n]⟩
    obtain ⟨a, l⟩ := h.compact.isCompact.exists_isLeast n
    obtain ⟨b, g⟩ := h.compact.isCompact.exists_isGreatest n
    refine ⟨Icc a b, isCompact_Icc, o.out (s l.1) (s g.1), fun τ m => (not_and_or.1 m).imp ?_ ?_⟩ <;>
      refine fun m x y => image_eq_zero_of_notMem_tsupport fun t => m ?_
    exacts [(l.2 t).trans y, (le_of_not_ge y).trans (g.2 t)]
  have t : tsupport ψ ⊆ K := closure_minimal (support_subset_iff'.2 fun τ m => (k τ m).elim setIntegral_eq_zero_of_forall_eq_zero
    fun k => (setIntegral_eq_integral_of_forall_compl_eq_zero k).trans z) c.isClosed
  exact ⟨ψ, ⟨contDiff_infty_iff_deriv.2 ⟨fun τ => (d τ).differentiableAt, e ▸ h.smooth⟩, c.of_isClosed_subset isClosed_closure t⟩,
    t.trans n, e, fun _ => rfl⟩

theorem eq_zero_of_cutoffs {f : ℝ → ℝ} {N : Set ℝ} (o : IsOpen N) (c : ContinuousOn f N)
    (h : ∀ χ, Cutoff χ → tsupport χ ⊆ N → ∫ τ, χ τ * f τ = 0) : EqOn f 0 N :=
  Measure.eqOn_open_of_ae_eq (μ := volume) ((ae_restrict_iff' o.measurableSet).2 <|
    o.ae_eq_zero_of_integral_contDiff_smul_eq_zero (c.locallyIntegrableOn o.measurableSet) fun χ a b s => h χ ⟨a, b⟩ s) o c continuousOn_const

theorem hasDerivAt_of_cutoffs {f g : ℝ → ℝ} (c : Continuous f) (k : Continuous g)
    (h : ∀ χ, Cutoff χ → ∫ τ, deriv χ τ * f τ + χ τ * g τ = 0) (τ : ℝ) : HasDerivAt f (g τ) τ := by
  obtain ⟨G, d⟩ : ∃ G : ℝ → ℝ, ∀ τ, HasDerivAt G (g τ) τ := ⟨_, fun τ => (k.integral_hasStrictDerivAt 0 τ).hasDerivAt⟩
  have cG : Continuous G := continuous_iff_continuousAt.2 fun τ => (d τ).continuousAt
  have int {χ u} (a : Cutoff χ) (b : Continuous u) : Integrable fun τ => χ τ * u τ :=
    (a.continuous.mul b).integrable_of_hasCompactSupport a.compact.mul_right
  have cu : Continuous fun τ => f τ - G τ := by fun_prop
  have z (χ) (a : Cutoff χ) (z : ∫ τ, χ τ = 0) : ∫ τ, χ τ * (f τ - G τ) = 0 := by
    obtain ⟨ψ, b, -, rfl, -⟩ := a.primitive z ordConnected_univ (subset_univ _)
    have := integral_eq_zero_of_hasDerivAt_of_integrable (fun τ => (smooth_hasDerivAt b.smooth τ).mul (d τ))
      ((int a cG).add (int b k)) (int b cG)
    have := congr($(h ψ b) - $this)
    rw [← integral_sub (by exact (int a c).add (int b k)) (by exact (int a cG).add (int b k))] at this
    simpa [mul_sub] using this
  obtain ⟨β, b, -, -, -, o⟩ := exists_cutoff (τ := 0) univ_mem
  have := eq_zero_of_cutoffs (f := fun τ => f τ - G τ - ∫ τ, β τ * (f τ - G τ)) isOpen_univ (by fun_prop) fun χ a _ => by
    have := z (fun τ => χ τ - (∫ x, χ x) * β τ) ⟨a.smooth.sub (contDiff_const.mul b.smooth), a.compact.sub b.compact.mul_left⟩
      (by rw [integral_sub a.integrable (b.integrable.const_mul _), integral_const_mul, o]; simp)
    simp only [sub_mul, mul_assoc] at this
    rw [integral_sub (int a cu) ((int b cu).const_mul _), integral_const_mul] at this
    simp only [mul_sub _ (f _ - G _)]
    rwa [integral_sub (int a cu) (a.integrable.mul_const _), integral_mul_const]
  convert (d τ).add_const (∫ τ, β τ * (f τ - G τ)) using 1
  ext x
  have := this (mem_univ x); simp only [Pi.zero_apply] at this; linarith

end

variable {C : Type} [TopologicalSpace C] [MeasurableSpace C] [Layered C] {f g : C → ℝ} {τ : ℝ} {K : Set ℝ} {χ : ℝ → ℝ}

scoped instance (priority := 40) weaklyLocallyCompact : WeaklyLocallyCompactSpace C :=
  ⟨fun a => ⟨_, isCompact_level (isCompact_closedBall (level a) 1), continuous_level.continuousAt (Metric.closedBall_mem_nhds _ one_pos)⟩⟩

def mean (f : C → ℝ) (τ : ℝ) : ℝ := ∫ a, f a ∂law τ

@[fun_prop] theorem continuous_mean (c : Continuous f) : Continuous (mean f) := Layered.continuous_law c

theorem integrable_law_of_on (c : ContinuousOn f (level ⁻¹' {τ})) : Integrable f (law τ) := by
  have := c.integrableOn_compact (μ := law τ) (isCompact_level isCompact_singleton)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (by exact ae_level τ)] at this

theorem integrable_law (c : Continuous f) : Integrable f (law τ) := integrable_law_of_on c.continuousOn
theorem mean_congr (h : ∀ a, level a = τ → f a = g a) : mean f τ = mean g τ := integral_congr_ae ((ae_level τ).mono h)
@[simp] theorem mean_const (c : ℝ) : mean (fun _ : C => c) τ = c := by simp [mean]
theorem mean_const_mul (c : ℝ) : mean (fun a => c * f a) τ = c * mean f τ := integral_const_mul ..

theorem mean_add (c : Continuous f) (k : Continuous g) : mean (fun a => f a + g a) τ = mean f τ + mean g τ :=
  integral_add (integrable_law c) (integrable_law k)

theorem mean_level_mul (χ : ℝ → ℝ) : mean (fun a => χ (level a) * f a) τ = χ τ * mean f τ :=
  (mean_congr (by simp +contextual)).trans (mean_const_mul _)

theorem mean_mono (c : Continuous f) (k : Continuous g) (h : ∀ a, level a = τ → f a ≤ g a) : mean f τ ≤ mean g τ :=
  integral_mono_ae (integrable_law c) (integrable_law k) ((ae_level τ).mono h)

theorem mean_pos {a : C} (c : Continuous f) (n : ∀ a, 0 ≤ f a) (h : f a ≠ 0) : 0 < mean f (level a) :=
  (integral_pos_iff_support_of_nonneg n (integrable_law c)).2 <|
    (Measure.mem_support_iff_forall _).1 (Layered.mem_support a) _ (c.isOpen_support.mem_nhds h)

theorem eq_zero_of_mean {a : C} (c : Continuous f) (h : mean (fun a => f a * f a) (level a) ≤ 0) : f a = 0 :=
  by_contra fun n => h.not_gt (mean_pos (by fun_prop) (fun _ => mul_self_nonneg _) (mul_ne_zero n n))

theorem hasCompactSupport_level (h : HasCompactSupport χ) : HasCompactSupport fun a : C => χ (level a) :=
  .intro (isCompact_level h) fun _ => image_eq_zero_of_notMem_tsupport

theorem hasCompactSupport_mean (h : HasCompactSupport f) : HasCompactSupport (mean f) :=
  .intro (h.isCompact.image continuous_level) fun _ m =>
    (mean_congr fun a e => image_eq_zero_of_notMem_tsupport fun t => m ⟨a, t, e⟩).trans (mean_const 0)

theorem integrable_mean (c : Continuous f) (h : HasCompactSupport f) : Integrable (mean f) :=
  (continuous_mean c).integrable_of_hasCompactSupport (hasCompactSupport_mean h)

variable (C) in
def vol : Measure C := RealRMK.rieszMeasure
  { toFun f := ∫ τ, mean f τ
    map_add' f g := (integral_congr_ae (.of_forall fun _ => mean_add f.continuous g.continuous)).trans
      (integral_add (integrable_mean f.continuous f.hasCompactSupport) (integrable_mean g.continuous g.hasCompactSupport))
    map_smul' c _ := (integral_congr_ae (.of_forall fun _ => mean_const_mul c)).trans (integral_const_mul ..)
    monotone' f g h := integral_mono (integrable_mean f.continuous f.hasCompactSupport) (integrable_mean g.continuous g.hasCompactSupport)
      fun _ => mean_mono f.continuous g.continuous fun a _ => h a }

instance : (vol C).Regular := RealRMK.regular_rieszMeasure _

theorem integral_vol (c : Continuous f) (h : HasCompactSupport f) : ∫ a, f a ∂vol C = ∫ τ, mean f τ :=
  RealRMK.integral_rieszMeasure _ ⟨⟨f, c⟩, h⟩

theorem integral_level_mul (c : Continuous f) (h : Cutoff χ) : ∫ a, χ (level a) * f a ∂vol C = ∫ τ, χ τ * mean f τ := by
  rw [integral_vol (by have := h.continuous; fun_prop) (by exact (hasCompactSupport_level h.compact).mul_right)]
  simp only [mean_level_mul]

instance : (vol C).IsOpenPosMeasure := by
  refine ⟨fun U o ⟨a, m⟩ z => ?_⟩
  obtain ⟨f, e, s, c, b⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := a)) o.isClosed_compl (by simpa)
  have := (continuous_mean f.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (hasCompactSupport_mean c)
    (fun _ => integral_nonneg fun a => (b a).1) (mean_pos (a := a) f.continuous (fun a => (b a).1) (by simp [e rfl])).ne'
  rw [← integral_vol f.continuous c] at this
  exact this.ne' (integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 z).mono fun _ n => s n))

theorem eq_zero_of_integral (c : Continuous f) (k : HasCompactSupport f) (h : ∫ a, f a * f a ∂vol C ≤ 0) (a : C) : f a = 0 :=
  by_contra fun n => h.not_gt ((c.mul c).integral_pos_of_hasCompactSupport_nonneg_nonzero k.mul_left (fun _ => mul_self_nonneg _) (mul_ne_zero n n))

end QuaternionForms.Position
