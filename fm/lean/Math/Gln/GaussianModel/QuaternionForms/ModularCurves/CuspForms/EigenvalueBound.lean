import Gln.GaussianModel.QuaternionForms.ModularCurves.CuspForms.EulerProduct

namespace QuaternionForms.Modular.Forms
open Filter Finset Complex MeasureTheory
open UpperHalfPlane hiding I
open scoped Real
variable {N : ℕ} [NeZero N] {f : ℍ → ℂ} {a : ℕ → ℂ} (hf : f ∈ cusp N)
include hf

theorem bessel : ∃ C : ℝ, ∀ y > 0, ∀ s : Finset ℕ, ∑ n ∈ s, (Real.exp (-(2 * π * n * y)) * ‖coef f n‖) ^ 2 ≤ (C / y) ^ 2 := by
  obtain ⟨C, b⟩ := CuspFormClass.exists_bound (toCuspForm hf)
  refine ⟨C, fun y p s => ?_⟩
  let F (u : ℝ) := f ⟨u + y * I, by simpa⟩
  have le (u) : ‖F u‖ ≤ C / y := by simpa [UpperHalfPlane.im] using! b ⟨u + y * I, by simpa⟩
  have c : Continuous F := hf.1.1.continuous.comp (by fun_prop)
  have e (n : ℕ) : fourierCoeffOn one_pos F n = Real.exp (-(2 * π * n * y)) * coef f n := by
    rw [coef, qExpansion_coeff_eq_intervalIntegral one_pos (periodic_one hf) hf.1.1 (tame_zero hf.1).isBoundedAtImInfty n p, fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, ofReal_one, one_mul, ← intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc, F]
    congr 1; ext u; congr 1
    simp only [fourier_coe_apply, Function.Periodic.qParam, ← exp_nat_mul, one_div, ← exp_neg, ofReal_exp, ← exp_add]
    congr 1; push_cast; grind [I_sq]
  refine le_trans ?_ ((sum_le_hasSum (s.map Nat.castEmbedding) (fun _ _ => sq_nonneg _)
    (hasSum_sq_fourierCoeffOn one_pos (.of_bound c.aestronglyMeasurable _ (.of_forall le)))).trans ?_)
  · simp [e, -ofReal_exp]
  simpa using (le_abs_self _).trans (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (f := (‖F ·‖ ^ 2)) (C := (C / y) ^ 2)
    fun u _ => by simpa using pow_le_pow_left₀ (norm_nonneg _) (le u) 2)

theorem summable_sq : Summable fun n => ‖coef f n‖ ^ 2 / n ^ 3 := by
  obtain ⟨C, b⟩ := bessel hf
  let B := (2 * C / Real.exp (-(2 * π))) ^ 2
  have step (j : ℕ) : ∑ n ∈ Ico (2 ^ j) (2 ^ (j + 1)), ‖coef f n‖ ^ 2 / n ^ 3 ≤ B / 2 ^ j := by
    refine le_trans ?_ ((div_le_div_of_nonneg_right (c := Real.exp (-(2 * π)) ^ 2 * (2 ^ j) ^ 3) (b (2 ^ (j + 1))⁻¹ (by positivity) (Ico (2 ^ j) (2 ^ (j + 1))))
      (by positivity)).trans_eq (by simp only [B]; field_simp; ring))
    rw [sum_div]
    refine sum_le_sum fun n m => ?_
    rw [← mul_div_mul_left _ _ (pow_ne_zero 2 (Real.exp_ne_zero (-(2 * π)))), ← mul_pow, mul_assoc (2 * π)]
    gcongr (Real.exp (-?_) * _) ^ 2 / (_ * ?_ ^ 3)
    exacts [mul_le_of_le_one_right (by positivity) (mul_inv_le_one_of_le₀ (mod_cast (mem_Ico.1 m).2.le) (by positivity)), mod_cast (mem_Ico.1 m).1]
  have sum (j : ℕ) : ∑ n ∈ range (2 ^ j), ‖coef f n‖ ^ 2 / n ^ 3 ≤ 2 * B - 2 * B / 2 ^ j := by
    induction j with
    | zero => simp
    | succ j h => grw [← sum_range_add_sum_Ico _ (Nat.pow_le_pow_right two_pos j.le_succ), h, step]; exact le_of_eq (by ring)
  exact summable_of_sum_range_le (fun _ => by positivity) fun n => (sum_le_sum_of_subset_of_nonneg (range_mono Nat.lt_two_pow_self.le)
    fun _ _ _ => by positivity).trans ((sum n).trans (sub_le_self _ (by positivity)))

theorem frequently_small (h0 : f ≠ 0) (ha : ∀ q, q.Prime → hecke N q f = a q • f) : ∃ᶠ q : ℕ in atTop, q.Prime ∧ ‖a q‖ < q - 1 := by
  have he : EigenSeq N a (coef f) := ⟨CuspFormClass.qExpansion_coeff_zero (toCuspForm hf) one_pos (by simp), fun q hq n => by
    have : HasCoef (a q • f) fun n => a q * coef f n := fun τ => by simpa [mul_assoc] using (hasCoef hf τ).mul_left (a q)
    rw [((hasCoef hf).hecke hq.pos).eq (hecke_mem hq hf), ha q hq, ← this.eq ((cusp N).smul_mem _ hf)]⟩
  have h1 : coef f 1 ≠ 0 := fun h1 => h0 <| funext fun τ => (hasCoef hf τ).unique <| hasSum_zero.congr_fun fun n =>
    mul_eq_zero_of_left (by simpa using he.mul (n := 1) (u := 0) (by simpa) n (by simp)) _
  refine fun h => not_summable_one_div_on_primes (((summable_sq hf).mul_left (4 / ‖coef f 1‖ ^ 2)).of_norm_bounded_eventually_nat (h.mono fun q l => ?_))
  by_cases hq : q.Prime
  swap; · simp [hq]; positivity
  have two : (2 : ℝ) ≤ q := mod_cast hq.two_le
  replace l : q / 2 ≤ ‖a q‖ := by grind
  grw [show coef f q = a q * coef f 1 by simpa [heckeSeq, hq.ne_one] using he.2 q hq 1, norm_mul, ← l]
  simp [hq]; field_simp; norm_num

end QuaternionForms.Modular.Forms
