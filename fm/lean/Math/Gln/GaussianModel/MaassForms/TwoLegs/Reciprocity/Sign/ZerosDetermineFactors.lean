import Gln.GaussianModel.Foundations.Motives.Conductors.FunctionalEquationRigidity
import Gln.GaussianModel.Foundations.Zeros.RiemannZeta.Hadamard

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Sign
open GaussianFoundations Complex Filter Topology Set MeasureTheory GaussianFoundations.Zeros GaussianFoundations.Zeros.LFun GaussianFoundations.Zeros.Zeta
open GaussianFoundations.Motives.Conductors (Completes logLocalFactorProduct ae_zero_of_real)
variable {a b w : ℝ → ℂ} {d : ℝ} {s c : ℂ} {r r' : ℕ} {f g Λ Λ' : ℂ → ℂ}

structure Completed (a : ℝ → ℂ) (r : ℕ) (Λ : ℂ → ℂ) : Prop extends Completes a r Λ where
  order : IsEntireOfOrderOne Λ
  riemann (s : ℂ) : Λ s = 0 → s.re = 1 / 2

theorem slow (h : IsEntireOfOrderOne f) (rh : ∀ s, f s = 0 → s.re = 1 / 2) (l : c.re = 1 / 2) (n : f c ≠ 0) : Slow fun u => f (c + u * I) := by
  have := h.1
  refine ⟨by fun_prop, by simpa, fun u z => ⟨u.re, Complex.ext rfl (Eq.symm (by simpa [l] using rh _ z))⟩, fun ε p => ?_⟩
  obtain ⟨C, b⟩ := h.2 2⁻¹ (by simp)
  obtain ⟨D, le⟩ := rpow_le_add (K := 18 / ε) (p := 1 + 2⁻¹) (q := 2) (by positivity) (by positivity) (by norm_num)
  have T := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [T.eventually_ge_atTop ‖c‖, T.eventually (((Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop
    (half_pos p))).atTop_mul_const (norm_pos_iff.2 n)).eventually_ge_atTop (|C| * Real.exp (ε / 18 * D)))] with R big small u e
  have k : ‖c + u * I‖ ≤ 3 * R + 1 := by grw [norm_add_le]; simp [e]; linarith
  have m : (3 * R + 1 : ℝ) ^ (1 + 2⁻¹ : ℝ) ≤ ε / 18 * D + ε / 2 * R ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le (3 * R) (by positivity)) (show 0 ≤ ε / 18 by positivity)
    rw [← mul_assoc, show ε / 18 * (18 / ε) = 1 by field_simp, Real.rpow_two] at this
    linarith
  grw [b, le_abs_self C, k, m, Real.exp_add, ← mul_assoc, small]
  simp only [Function.comp, zero_mul, add_zero]
  rw [mul_right_comm, ← Real.exp_add, ← add_mul, add_halves]

theorem second_turn (d : Differentiable ℂ f) {u : ℂ} (n : f (c + u * I) ≠ 0) :
    -deriv (logDeriv fun u => f (c + u * I)) u = deriv (logDeriv f) (c + u * I) := by
  have D (u : ℂ) := (hasDerivAt_mul_const (x := u) I).const_add c
  have : (logDeriv fun u => f (c + u * I)) = fun u => logDeriv f (c + u * I) * I := funext fun u =>
    (logDeriv_comp (d _) (D u).differentiableAt).trans (by rw [(D u).deriv])
  rw [this, show deriv (fun u => logDeriv f (c + u * I) * I) u = _ from (((differentiableAt_logDeriv d n).hasDerivAt.comp u (D u)).mul_const I).deriv]
  simp [mul_assoc]

theorem hadamard (h : IsEntireOfOrderOne f) (k : IsEntireOfOrderOne g) (rf : ∀ s, f s = 0 → s.re = 1 / 2) (rg : ∀ s, g s = 0 → s.re = 1 / 2)
    (same : ∀ s : ℂ, s.re = 1 / 2 → analyticOrderAt f s = analyticOrderAt g s) (l : s.re ≠ 1 / 2) : deriv (logDeriv f) s = deriv (logDeriv g) s := by
  obtain ⟨c, re, n⟩ : ∃ c : ℂ, c.re = 1 / 2 ∧ f c ≠ 0 := by
    by_contra! z
    have line : Continuous fun t : ℝ => 1 / 2 + t * I := by fun_prop
    exact l (rf s ((h.1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ _)
      (((line.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto_nhdsWithin fun _ => by simp).frequently (.of_forall fun t => z _ (by simp))) trivial))
  have n' : g c ≠ 0 := by rwa [← (k.1.analyticAt c).analyticOrderAt_eq_zero, ← same c re, (h.1.analyticAt c).analyticOrderAt_eq_zero]
  obtain ⟨u, rfl⟩ : ∃ u, c + u * I = s := ⟨(s - c) / I, by rw [div_mul_cancel₀ _ I_ne_zero]; ring⟩
  have order (f : ℂ → ℂ) (t : ℝ) : analyticOrderAt (fun u => f (c + u * I)) t = analyticOrderAt f (c + t * I) :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun u => c + u * I) (by fun_prop) (by simp)
  rw [← second_turn h.1 (mt (rf _) l), ← second_turn k.1 (mt (rg _) l), ← (slow h rf re n).tsum_eq (mt (rf _) l), ← (slow k rg re n').tsum_eq (mt (rg _) l)]
  exact tsum_congr fun t => by simp only [analyticOrderNatAt, order, same (c + t * I) (by simpa using re)]

open Classical in
def polar (ξ : ℝ) : ℂ := if ξ ∈ range fun n : ℕ => Real.log n then 0 else (1 - Real.exp (-2 * ξ) : ℝ) * (1 + exp (1 * ξ))

@[simp] theorem polar_log (n : ℕ) : polar (Real.log n) = 0 := by simp [polar]

theorem laplace_polar (l : 1 < s.re) :
    Integrable (fun ξ => rampExponential s ξ * polar ξ) primeMeasure ∧ ∫ ξ, rampExponential s ξ * polar ξ ∂primeMeasure = 1 / s ^ 2 + 1 / (s - 1) ^ 2 := by
  have p := one_pos.trans l
  have q : 0 < (s - 1).re := by simpa
  have ae : (fun ξ => rampExponential s ξ + rampExponential (s - 1) ξ) =ᵐ[volume.restrict (Ioi 0)] fun ξ => (1 - Real.exp (-2 * ξ))⁻¹ • (rampExponential s ξ * polar ξ) := by
    filter_upwards [(countable_range fun n : ℕ => Real.log n).ae_notMem _, ae_restrict_mem measurableSet_Ioi] with ξ no pos
    rw [polar, ite_eq_right no, mul_left_comm, ← real_smul, inv_smul_smul₀ (primeDensity_pos pos).ne', mul_one_add, expTestFunction_mul_exp]
  have i : Integrable (fun ξ => rampExponential s ξ * polar ξ) primeMeasure :=
    integrable_primeMeasure.2 ⟨((integrable_rampExponential p).add (integrable_rampExponential q)).integrableOn.congr ae, by simp⟩
  refine ⟨i, ?_⟩
  rw [integral_primeMeasure i, ← integral_congr_ae ae, setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ n => by simp [rampExponential, notMem_Ioi.1 n],
    integral_add (integrable_rampExponential p) (integrable_rampExponential q), integral_expTestFunction p, integral_expTestFunction q]
  simp

theorem laplace (h : Completes a r Λ) (l : 1 < s.re) : Integrable (fun ξ => rampExponential s ξ * (a ξ - r * polar ξ)) primeMeasure ∧
    deriv (logDeriv Λ) s = ∫ ξ, rampExponential s ξ * (a ξ - r * polar ξ) ∂primeMeasure := by
  obtain ⟨B, A, e⟩ := h.eq
  obtain ⟨d, b⟩ := h.bound
  obtain ⟨i, int⟩ := laplace_polar l
  have j := integrable_expTestFunction_mul h.measurable b l
  simp only [mul_sub, mul_left_comm (rampExponential s _)]
  refine ⟨j.sub (i.const_mul _), ?_⟩
  replace e s (l : 1 < s.re) : Λ s = exp (r * (log s + log (s - 1)) + LSeries (logCoeff a) s + arch k0 a s + B * s + A) := by
    simp only [e s l, logLocalFactorProduct, exp_add, exp_nat_mul, exp_log (slitPlane_ne_zero (slit l).1), exp_log (slitPlane_ne_zero (slit l).2)]; ring
  have d₁ {s : ℂ} (l : 1 < s.re) := (((((((hasDerivAt_id' s).clog (slit l).1).fun_add (((hasDerivAt_id' s).sub_const 1).clog (slit l).2)).const_mul
    (r : ℂ)).fun_add (LSeries_hasDerivAt (abscissa_lt b l))).fun_add (hasDerivAt_archimedean_k0 h.measurable b (one_pos.trans l))).fun_add
    (hasDerivAt_const_mul B)).add_const A
  have d₂ := ((((((hasDerivAt_const s 1).fun_div (hasDerivAt_id' s) (slitPlane_ne_zero (slit l).1)).fun_add
    ((hasDerivAt_const s 1).fun_div ((hasDerivAt_id' s).sub_const 1) (slitPlane_ne_zero (slit l).2))).const_mul (r : ℂ)).fun_add
    (LSeries_hasDerivAt (f := LSeries.logMul (logCoeff a)) (by simpa using abscissa_lt b l)).fun_neg).fun_add
    (hasDerivAt_archimedean_k1 h.measurable b (one_pos.trans l))).add_const B
  rw [(d₂.congr_of_eventuallyEq (((isOpen_re 1).eventually_mem l).mono fun u l => ?_)).deriv, integral_sub j (i.const_mul _), integral_const_mul, int,
    integral_expTestFunction_mul_eq_LSeries h.measurable b l]
  · simp only [logMul_logMul]; ring
  · rw [logDeriv_apply, ((d₁ l).cexp.congr_of_eventuallyEq (((isOpen_re 1).eventually_mem l).mono fun u l => e _ l)).deriv, e _ l]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)

theorem Completed.principle (h : Completed a r Λ) (k : Completed b r' Λ') (same : ∀ s : ℂ, 0 < s.re → s.re < 1 → analyticOrderAt Λ s = analyticOrderAt Λ' s)
    {p j : ℕ} (hp : p.Prime) (pos : 0 < j) : a (j * Real.log p) = b (j * Real.log p) := by
  let w ξ := a ξ - r * polar ξ - (b ξ - r' * polar ξ)
  have key {s : ℂ} (l : 1 < s.re) : Integrable (fun ξ => rampExponential s ξ * w ξ) primeMeasure ∧ ∫ ξ, rampExponential s ξ * w ξ ∂primeMeasure = 0 := by
    obtain ⟨i, e⟩ := laplace h.toCompletes l; obtain ⟨i', e'⟩ := laplace k.toCompletes l
    simp only [w, mul_sub _ (_ - _)]
    exact ⟨i.sub i', by
      rw [integral_sub i i', ← e, ← e', hadamard h.order k.order h.riemann k.riemann (fun s e => same s (by linarith) (by linarith)) (by linarith), sub_self]⟩
  have ae := ae_zero_of_real (key (s := 2) (by simp)).1 (fun ξ l => by simp [rampExponential, l]) fun s l => by
    simp only [mul_right_comm _ _ (exp _), expTestFunction_mul_exp, (key (s := 2 - s) (by simp [l])).2, zero_im]
  have q := hp.isPrimePow.pow pos.ne'
  rw [← Real.log_pow, ← Nat.cast_pow]
  generalize p ^ j = n at q
  have l : 0 < Real.log n := Real.log_pos (mod_cast q.one_lt)
  have : 0 < Real.log n → rampExponential 2 (Real.log n) * w (Real.log n) = 0 := by_contra fun ne => by
    simpa [primeMeasure_log q.ne_zero, (ArithmeticFunction.vonMangoldt_pos_iff.2 q).not_ge] using
      measure_mono_null (s := {Real.log n}) (singleton_subset_iff.2 (by exact ne)) (ae_iff.1 ae)
  simpa only [rampExponential, w, polar_log, mul_zero, sub_zero, mul_eq_zero, ofReal_eq_zero, max_eq_left l.le, l.ne', exp_ne_zero, false_or, sub_eq_zero] using this l

end Maass.Legs.ReciprocityClassField.Sign
