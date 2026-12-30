import Mathlib

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Curves
open MeasureTheory Set Complex
open scoped FourierTransform ContDiff RealInnerProductSpace
variable {X E : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {R c : ℝ} {k : X → ℝ}

theorem exp_eq_ridges (a : ℂ) {x : ℝ} (h : |x| ≤ R) :
    exp (a * x) = exp (a * ↑(-R)) + a * exp (a * ↑(-R)) * ↑(max (x - -R) 0) + ∫ s in Icc (-R) R, a ^ 2 * exp (a * s) * ↑(max (x - s) 0) := by
  obtain ⟨lo, hi⟩ := abs_le.1 h
  have d (s : ℝ) : HasDerivAt (fun s : ℝ => exp (a * s) * (a * (x - s) + 1)) (a ^ 2 * exp (a * s) * (x - s)) s := by
    have i := (hasDerivAt_id' s).ofReal_comp
    exact ((i.const_mul a).cexp.mul (((i.const_sub (x : ℂ)).const_mul a).add_const 1)).congr_deriv (by push_cast; ring)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc_right hi) fun s m => by simp [show x ≤ s by grind],
    setIntegral_congr_fun (g := fun s : ℝ => a ^ 2 * exp (a * s) * (x - s)) measurableSet_Icc fun s m => by simp [m.2], integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le lo, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (Continuous.intervalIntegrable (by fun_prop) ..),
    max_eq_left (sub_nonneg.2 lo)]
  push_cast; ring

theorem norm_integral_exp_mul_le {v : X → ℝ} (i : Integrable k μ) (m : Measurable v) (n : 0 ≤ R) (b : ∀ x, |v x| ≤ R) (one : |∫ x, k x ∂μ| ≤ c)
    (h : ∀ s ∈ Icc (-R) R, |∫ x, max (v x - s) 0 * k x ∂μ| ≤ c) (t : ℝ) : ‖∫ x, exp (t * I * v x) * k x ∂μ‖ ≤ (1 + |t| + 2 * R * t ^ 2) * c := by
  let F (x) (s : ℝ) : ℂ := (t * I) ^ 2 * exp (t * I * s) * ↑(max (v x - s) 0 * k x)
  have le (x) {s} (l : -R ≤ s) : ‖max (v x - s) 0‖ ≤ 2 * R := by have := b x; rw [Real.norm_eq_abs]; grind
  have j : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Icc (-R) R))) :=
    ((i.comp_fst _).bdd_mul (by fun_prop) ((Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)).mono fun x m => le x.1 m.1)).ofReal.bdd_mul
      (c := t ^ 2) (by fun_prop) (by simp [norm_exp])
  have i₁ := (i.ofReal (𝕜 := ℂ)).const_mul (exp (t * I * ↑(-R)))
  have i₂ := ((i.bdd_mul (by fun_prop) (.of_forall (le · le_rfl))).ofReal (𝕜 := ℂ)).const_mul (t * I * exp (t * I * ↑(-R)))
  have e x : exp (t * I * v x) * k x = exp (t * I * ↑(-R)) * k x + t * I * exp (t * I * ↑(-R)) * ↑(max (v x - -R) 0 * k x) + ∫ s in Icc (-R) R, F x s := by
    rw [exp_eq_ridges _ (b x)]; simp only [F, ofReal_mul, ← mul_assoc, integral_mul_const, add_mul]
  simp only [e]
  rw [integral_add (by exact i₁.add i₂) (by exact j.integral_prod_left), integral_add (by exact i₁) (by exact i₂), integral_integral_swap j]
  simp only [F, integral_const_mul, integral_complex_ofReal]
  grw [norm_add₃_le, norm_setIntegral_le_of_norm_le_const (s := Icc (-R) R) (C := t ^ 2 * c) (by simp) fun s m => by
    simpa [norm_exp] using mul_le_mul_of_nonneg_left (h s m) (sq_nonneg t)]
  have := mul_le_mul_of_nonneg_left (h (-R) (by simpa)) (abs_nonneg t)
  simp [norm_exp, n] at this ⊢; linarith

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ) in
theorem exists_le_of_ridges {f : E → ℝ} {u : X → E} (d : ContDiff ℝ ∞ f) (m : Measurable u) (p : 0 < R) (b : ∀ x, ‖u x‖ ≤ R) (c : ℝ) :
    ∃ C, ∀ k, Integrable k μ → |∫ x, k x ∂μ| ≤ c → (∀ y, ‖y‖ ≤ 1 → ∀ s ∈ Icc (-R) R, |∫ x, max (⟪y, u x⟫ - s) 0 * k x ∂μ| ≤ c) → |∫ x, f (u x) * k x ∂μ| ≤ C := by
  obtain ⟨g, e⟩ : ∃ g : SchwartzMap E ℂ, ∀ x, f (u x) = ∫ y, exp (↑(2 * Real.pi * ⟪y, u x⟫) * I) * g y := by
    let β : ContDiffBump (0 : E) := ⟨R, R + 1, p, lt_add_one R⟩
    let g := ((β.hasCompactSupport.mul_right (f' := f)).comp_left ofReal_zero).toSchwartzMap (ofRealCLM.contDiff.comp (β.contDiff.mul d))
    refine ⟨𝓕 g, fun x => .trans ?_ (Real.fourierInv_eq' _ _)⟩
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]; simp [g, β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (b x))]
  have a : Integrable fun y : E => (1 + 2 * Real.pi * ‖y‖ + 2 * R * (2 * Real.pi * ‖y‖) ^ 2) * c * ‖g y‖ :=
    ((((g.integrable_pow_mul volume 0).add ((g.integrable_pow_mul volume 1).const_mul (2 * Real.pi))).add
      ((g.integrable_pow_mul volume 2).const_mul (2 * R * (2 * Real.pi) ^ 2))).const_mul c).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)
  refine ⟨∫ y : E, (1 + 2 * Real.pi * ‖y‖ + 2 * R * (2 * Real.pi * ‖y‖) ^ 2) * c * ‖g y‖, fun k i one h => ?_⟩
  have j : Integrable (Function.uncurry fun x y => exp (↑(2 * Real.pi * ⟪y, u x⟫) * I) * (k x * g y)) (μ.prod volume) :=
    (i.ofReal.mul_prod g.integrable).bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) (by simp [norm_exp])
  rw [← Real.norm_eq_abs, ← norm_real, ← integral_complex_ofReal]
  simp only [ofReal_mul (f _), e, ← integral_mul_const (k _ : ℂ), mul_assoc (exp _), mul_comm (g _), integral_integral_swap j]
  refine norm_integral_le_of_norm_le a (.of_forall fun y => ?_)
  obtain ⟨w, l, e⟩ : ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ z, ⟪y, z⟫ = ‖y‖ * ⟪w, z⟫ := ⟨‖y‖⁻¹ • y, by by_cases z : y = 0 <;> simp [norm_smul, z, real_inner_smul_left]⟩
  have := norm_integral_exp_mul_le i (by fun_prop) p.le (fun x => (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_left (norm_nonneg _) l).trans (b x))) one (h w l) (2 * Real.pi * ‖y‖)
  rw [abs_of_nonneg (by positivity)] at this
  simp only [← mul_assoc (exp _), integral_mul_const, norm_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ this) (norm_nonneg _)
  congr 2; ext x; rw [e]; push_cast; ring_nf

end GaussianFoundations.SlidingFunctions.Curves
