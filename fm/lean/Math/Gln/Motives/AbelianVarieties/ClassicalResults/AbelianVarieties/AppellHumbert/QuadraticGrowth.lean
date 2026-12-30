import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.AnalyticStatements

noncomputable section
namespace AbelianMotives.ClassicalResults₂.AppellHumbert₂
open Complex Metric Filter Topology

namespace QuadAux

theorem norm_le {h : ℂ → ℂ} {C : ℝ} (hd : Differentiable ℂ h)
    (hC : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 2 ^ n → (h z).re ≤ C * 5 ^ n) (n : ℕ) (z : ℂ) (hz : ‖z‖ = 2 ^ n) :
    ‖h z‖ ≤ (10 * (|C| + 1) + 3 * ‖h 0‖) * 5 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h5 : (1 : ℝ) ≤ 5 ^ n := one_le_pow₀ (by norm_num)
  have hb := Complex.borelCaratheodory (f := h) (M := (|C| + 1) * 5 ^ (n + 1)) (R := 2 ^ (n + 1)) (z := z)
    (by positivity) hd.differentiableOn (fun x hx => by
      have := hC (n + 1) x (mem_ball_zero_iff.1 hx).le
      refine this.trans ?_
      gcongr
      linarith [le_abs_self C]) (by positivity) (by
      rw [mem_ball_zero_iff, hz, pow_succ]; linarith)
  have e1 : (2 : ℝ) ^ (n + 1) - 2 ^ n = 2 ^ n := by ring
  have e2 : (2 : ℝ) ^ (n + 1) + 2 ^ n = 3 * 2 ^ n := by ring
  rw [hz, e1, e2, mul_div_cancel_right₀ _ h2.ne', ← mul_assoc ‖h 0‖, mul_div_cancel_right₀ _ h2.ne', pow_succ] at hb
  nlinarith [mul_le_mul_of_nonneg_left h5 (norm_nonneg (h 0))]

theorem iteratedDeriv_eq_zero {h : ℂ → ℂ} {C : ℝ} (hd : Differentiable ℂ h)
    (hC : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 2 ^ n → (h z).re ≤ C * 5 ^ n) {k : ℕ} (hk : 3 ≤ k) :
    iteratedDeriv k h 0 = 0 := by
  set K := 10 * (|C| + 1) + 3 * ‖h 0‖ with hK
  have hK0 : 0 ≤ K := by positivity
  have hb : ∀ n : ℕ, ‖iteratedDeriv k h 0‖ ≤ k.factorial * K * (5 / 8) ^ n := fun n => by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 2 ^ n) (f := h) k
      (by positivity) hd.diffContOnCl (fun z hz => norm_le hd hC n z (mem_sphere_zero_iff_norm.1 hz))
    refine h1.trans ?_
    have h8 : (8 : ℝ) ^ n ≤ (2 ^ n) ^ k := by
      have : (8 : ℝ) ^ n = (2 ^ n) ^ 3 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hk
    rw [div_pow, ← mul_div_assoc, ← mul_assoc]
    gcongr
  have ht : Tendsto (fun n : ℕ => (k.factorial : ℝ) * K * (5 / 8) ^ n) atTop (𝓝 (k.factorial * K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at ht
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht hb)

theorem apply_one {h : ℂ → ℂ} {C : ℝ} (hd : Differentiable ℂ h)
    (hC : ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ 2 ^ n → (h z).re ≤ C * 5 ^ n) :
    h 1 = h 0 + deriv h 0 + 2⁻¹ * deriv (deriv h) 0 := by
  rw [← Complex.taylorSeries_eq_of_entire' 0 1 hd, tsum_eq_sum (s := Finset.range 3) (fun k hk => by
    rw [iteratedDeriv_eq_zero hd hC (by simpa using hk)]; simp)]
  simp [Finset.sum_range_succ, iteratedDeriv_succ]

end QuadAux

theorem quad (h1 : StOsgood) : StQuad := by
  intro g f C hf hC
  have ha : AnalyticOnNhd ℂ f Set.univ := h1 g _ f isOpen_univ hf.differentiableOn
  have hD : DifferentiableAt ℂ (fderiv ℂ f) 0 := (ha.fderiv 0 trivial).differentiableAt
  refine ⟨f 0, fderiv ℂ f 0, (2⁻¹ : ℂ) • fderiv ℂ (fderiv ℂ f) 0, fun v => ?_⟩
  have hl : ∀ t : ℂ, HasDerivAt (fun t : ℂ => t • v) v t := fun t => by
    simpa using (hasDerivAt_id t).smul_const v
  have d1 : ∀ t : ℂ, HasDerivAt (fun t : ℂ => f (t • v)) (fderiv ℂ f (t • v) v) t := fun t =>
    (hf (t • v)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have e1 : deriv (fun t : ℂ => f (t • v)) = fun t => fderiv ℂ f (t • v) v := funext fun t => (d1 t).deriv
  have d2 : HasDerivAt (fun t : ℂ => fderiv ℂ f (t • v)) (fderiv ℂ (fderiv ℂ f) 0 v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hD.hasFDerivAt (hl 0) (by simp)
  have d3 : HasDerivAt (fun t : ℂ => fderiv ℂ f (t • v) v) (fderiv ℂ (fderiv ℂ f) 0 v v) 0 := by
    simpa using d2.clm_apply (hasDerivAt_const (0 : ℂ) v)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖v‖ (one_lt_two (α := ℝ))
  have := QuadAux.apply_one (h := fun t : ℂ => f (t • v)) (C := C * 5 ^ m) (fun t => (d1 t).differentiableAt)
    (fun n z hz => by
      have := hC (m + n) (z • v) (by
        rw [norm_smul, pow_add, mul_comm]
        exact mul_le_mul hm.le hz (norm_nonneg _) (by positivity))
      rwa [pow_add, ← mul_assoc] at this)
  rw [e1, d3.deriv] at this
  simpa using this

end AbelianMotives.ClassicalResults₂.AppellHumbert₂
