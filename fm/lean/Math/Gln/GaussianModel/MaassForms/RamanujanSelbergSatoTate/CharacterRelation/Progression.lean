import Gln.GaussianModel.MaassForms.RamanujanSelbergSatoTate.CharacterRelation.EulerRelation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

noncomputable section
namespace Maass.Further.Relation
open Filter Topology Complex Finset Statement Polynomial
open scoped Real

variable {N ℓ p m : ℕ} {c s : ℂ}

def point (ℓ : ℕ) (s : ℂ) (n : ℤ) : ℂ := s + (n * (2 * π / Real.log ℓ) : ℝ) * I

@[simp] theorem point_re (n : ℤ) : (point ℓ s n).re = s.re := by rw [point, add_re, mul_I_re, ofReal_im, neg_zero, add_zero]

theorem point_im (n : ℤ) : (point ℓ s n).im = s.im + n * (2 * π / Real.log ℓ) := by rw [point, add_im, mul_I_im, ofReal_re]

theorem one_sub_point (n : ℤ) : 1 - point ℓ s n = point ℓ (1 - s) (-n) := by
  simp only [point]
  push_cast
  ring

theorem cpow_eq_exp (h : p.Prime) (s : ℂ) : (p : ℂ) ^ s = exp (Real.log p * s) := by
  rw [cpow_def_of_ne_zero (mod_cast h.ne_zero), natCast_log]

theorem cpow_point (h : ℓ.Prime) (n : ℤ) : (ℓ : ℂ) ^ (-point ℓ s n) = ℓ ^ (-s) := by
  have := ofReal_ne_zero.2 h.log_pos.ne'
  rw [cpow_eq_exp h, cpow_eq_exp h, exp_eq_exp_iff_exists_int, point]
  generalize Real.log ℓ = x at this
  refine ⟨-n, ?_⟩
  push_cast
  field_simp
  ring

theorem eventually_im_ne (h : ℓ.Prime) (s : ℂ) (y : ℝ) : ∀ᶠ n in cofinite, (point ℓ s n).im ≠ y :=
  (Function.Injective.tendsto_cofinite (f := fun n => (point ℓ s n).im) fun n k e => by
    have := h.log_pos
    simp only [point_im, add_right_inj] at e
    exact Int.cast_injective (mul_right_cancel₀ (div_pos Real.two_pi_pos this).ne' e)).eventually (eventually_cofinite_ne y)

theorem logs_independent (h : ℓ.Prime) (q : p.Prime) (ne : p ≠ ℓ) {n k : ℤ} (e : n * Real.log p = k * Real.log ℓ) : n = 0 := by
  have : p ^ n.natAbs = ℓ ^ k.natAbs := by
    have a := h.pos
    have b := q.pos
    refine Nat.cast_injective (R := ℝ) (Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_)
    simpa [abs_of_pos h.log_pos, abs_of_pos q.log_pos] using congr(|$e|)
  by_contra z
  exact ne (Nat.prime_eq_prime_of_dvd_pow q h (this ▸ dvd_pow_self p (by omega)))

theorem injective_cpow_point (h : ℓ.Prime) (q : p.Prime) (ne : p ≠ ℓ) (s : ℂ) : (fun n => (p : ℂ) ^ (-point ℓ s n)).Injective := by
  intro n k e
  simp only [cpow_eq_exp q, exp_eq_exp_iff_exists_int] at e
  obtain ⟨j, e⟩ := e
  have e := congr(im $e)
  have i : (j * (2 * π * I) : ℂ).im = j * (2 * π) := by simp
  simp only [add_im, i, im_ofReal_mul, neg_im, point_im] at e
  have := h.log_pos
  refine (sub_eq_zero.1 (logs_independent h q ne (n := k - n) (k := j) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_))).symm
  field_simp at e
  push_cast
  linear_combination e

theorem analyticAt_eval (q : p.Prime) (P : ℂ[X]) (s : ℂ) : AnalyticAt ℂ (fun s => P.eval ((p : ℂ) ^ (-s))) s :=
  (P.differentiable.analyticAt _).comp (analyticAt_cpow q s)

theorem hasOrder_other (h : ℓ.Prime) (q : p.Prime) (ne : p ≠ ℓ) {P : ℂ[X]} (z : P ≠ 0) (s : ℂ) :
    ∀ᶠ n in cofinite, HasOrder (fun s => P.eval ((p : ℂ) ^ (-s))) (point ℓ s n) 0 :=
  ((injective_cpow_point h q ne s).tendsto_cofinite.eventually P.roots.toFinset.eventually_cofinite_notMem).mono fun _ k =>
    .zero (analyticAt_eval q P _) (by simpa [z] using k)

theorem hasOrder_linear (h : ℓ.Prime) (c s : ℂ) : HasOrder (fun s => 1 - c * ℓ ^ (-s)) s (if c * ℓ ^ (-s) = 1 then 1 else 0) := by
  have a : AnalyticAt ℂ (fun s => 1 - c * ℓ ^ (-s)) s := analyticAt_const.sub (analyticAt_const.mul (analyticAt_cpow h s))
  split_ifs with e
  · refine .one a (by simp [e]) ?_
    rw [((((hasDerivAt_neg' s).const_cpow (c := ℓ) (.inl (mod_cast h.ne_zero))).const_mul c).const_sub 1).deriv, ← natCast_log]
    exact fun k => ofReal_ne_zero.2 h.log_pos.ne' (by linear_combination k - Real.log ℓ * e)
  · exact .zero a (sub_ne_zero.2 (Ne.symm e))

theorem hasOrder_gamma (h : ℓ.Prime) (μ s : ℂ) : ∀ᶠ n in cofinite, HasOrder (fun s => Gammaℝ (s + μ)) (point ℓ s n) 0 := by
  filter_upwards [eventually_im_ne h s (-μ.im)] with n ne
  have : HasOrder (fun s => (Gammaℝ (s + μ))⁻¹) (point ℓ s n) 0 :=
    .zero ((differentiable_Gammaℝ_inv.comp (differentiable_id.add_const μ)).analyticAt _) (inv_ne_zero fun e => by
      obtain ⟨k, e⟩ := Gammaℝ_eq_zero_iff.1 e
      exact ne (eq_neg_of_add_eq_zero_left (by simpa using congr(im $e))))
  simpa using this.inv

structure Reflects (ℓ m : ℕ) (L : ℂ → ℂ) (c : ℂ) : Prop where
  norm : ‖c‖ = 1 / √ℓ ^ m
  order (s : ℂ) : s.re < 0 → ∀ᶠ n in cofinite,
    meromorphicOrderAt L (point ℓ s n) = meromorphicOrderAt L (1 - point ℓ s n) + (if c * ℓ ^ (-s) = 1 then 1 else 0 : ℤ)

theorem re_of_zero (h : ℓ.Prime) (r : ‖c‖ = 1 / √ℓ ^ m) (e : c * ℓ ^ (-s) = 1) : s.re = -m / 2 := by
  have pos : (0 : ℝ) < ℓ := mod_cast h.pos
  have e := congr(Real.log ‖$e‖)
  rw [norm_mul, r, norm_natCast_cpow_of_pos h.pos, Real.log_mul (by positivity) (by positivity), Real.log_rpow pos, one_div,
    Real.log_inv, Real.log_pow, Real.log_sqrt pos.le, norm_one, Real.log_one, neg_re] at e
  exact mul_right_cancel₀ h.log_pos.ne' (by linear_combination -e)

theorem exists_zero (h : ℓ.Prime) (r : ‖c‖ = 1 / √ℓ ^ m) : ∃ s : ℂ, c * ℓ ^ (-s) = 1 := by
  have pos : (0 : ℝ) < ℓ := mod_cast h.pos
  have z : c ≠ 0 := norm_pos_iff.1 (by rw [r]; positivity)
  exact ⟨log c / Real.log ℓ, by rw [cpow_neg, cpow_eq_exp h, mul_div_cancel₀ _ (ofReal_ne_zero.2 h.log_pos.ne'), exp_log z, mul_inv_cancel₀ z]⟩

theorem meromorphic_zeta : Meromorphic riemannZeta := fun s =>
  MeromorphicAt.congr (f := fun s => (s - 1)⁻¹ * riemannZeta₁ s) (.mul (by fun_prop) (differentiable_riemannZeta₁.analyticAt s).meromorphicAt)
    (((eventually_cofinite_ne 1).filter_mono (nhdsNE_le_cofinite s)).mono fun _ n => (riemannZeta_eq_inv_sub_mul n).symm)

theorem zeta_ne_zero (k : s.re < 0) (i : s.im ≠ 0) : riemannZeta s ≠ 0 := fun e =>
  riemannZeta_ne_zero_of_one_lt_re (s := 1 - s) (by simp; linarith) (by
    rw [riemannZeta_one_sub (fun n e => i (by simp [e])) fun e => i (by simp [e]), e, mul_zero])

theorem isPower_zero (h : N ≠ 0) (a : ℕ → ℂ) : IsPower N a 0 fun s => riemannZeta s * ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s)) := by
  refine ⟨fun s => (meromorphic_zeta s).mul (.fun_prod fun p m =>
    (analyticAt_const.sub (analyticAt_cpow (Nat.prime_of_mem_primeFactors m) s)).meromorphicAt), 1, fun s k => ?_⟩
  have z := (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime}) (f := fun p : ℕ => (1 - (p : ℂ) ^ (-s))⁻¹)).1
    (riemannZeta_eulerProduct_hasProd k)
  have b := hasProd_subtype_iff_mulIndicator.1 (N.primeFactors.hasProd fun p : ℕ => 1 - (p : ℂ) ^ (-s))
  refine (hasProd_subtype_iff_mulIndicator (s := {p : ℕ | p.Prime ∧ ¬p ∣ N}) (f := symmetricFactor a 0 s)).2 ((z.mul b).congr_fun fun p => ?_)
  by_cases q : p.Prime
  · have : 1 - (p : ℂ) ^ (-s) ≠ 0 := fun e => (norm_cpow_lt q k.le).ne (by simp [← sub_eq_zero.1 e])
    by_cases d : p ∣ N <;> simp [Set.mulIndicator, q, d, h, this, symmetricFactor_eq]
  · simp [Set.mulIndicator, q]

theorem reflects_zero (h : ℓ.Prime) (N : ℕ) : Reflects ℓ 0 (fun s => riemannZeta s * ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) 1 := by
  have ne {p : ℕ} {s : ℂ} (q : p.Prime) (k : s.re ≠ 0) : (p : ℂ) ^ (-s) ≠ 1 := fun e => norm_cpow_ne_one q k (by simp [e])
  have o {s : ℂ} (k : s.re ≠ 0) (l : s.re ≠ 1) (z : riemannZeta s ≠ 0) :=
    (HasOrder.zero (analyticOn_riemannZeta s fun e => l congr(re $e)) z).mul (.prod (T := N.primeFactors) (F := fun p s => 1 - (p : ℂ) ^ (-s))
      fun p m => have q := Nat.prime_of_mem_primeFactors m; .zero (analyticAt_const.sub (analyticAt_cpow q s)) (sub_ne_zero.2 (ne q k).symm))
  refine ⟨by simp, fun s k => (eventually_im_ne h s 0).mono fun n i => ?_⟩
  have a : (point ℓ s n).re < 0 := by simpa
  have b : 1 < (1 - point ℓ s n).re := by simp; linarith
  rw [(o a.ne (by linarith) (zeta_ne_zero a i)).eq, (o (by linarith) b.ne' (riemannZeta_ne_zero_of_one_lt_re b)).eq]
  simp [ne h k.ne]

end Maass.Further.Relation
