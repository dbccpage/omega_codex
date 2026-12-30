import Gln.GaussianModel.Foundations.Hecke.LFunctions.Growth
import Gln.GaussianModel.Foundations.Motives.Conductors.FunctionalEquationRigidity

noncomputable section
namespace GaussianFoundations.Motives.Conductors
open Complex Filter Set MeasureTheory Zeros LFun NumberField Statement Module
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {m : ℕ} {Λ : ℂ → ℂ}

def archFactors : Submonoid (ℂ → ℂ) where
  carrier := {f | ∃ a d B A, Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧ ∀ s, 0 < s.re → f s = exp (arch k0 a s + B * s + A)}
  one_mem' := ⟨0, 0, 0, 0, measurable_const, by simp, by simp [arch]⟩
  mul_mem' := fun ⟨a, d, B, A, m, b, e⟩ ⟨a', d', B', A', m', b', e'⟩ =>
    ⟨a + a', d + d', B + B', A + A', m.add m', fun ξ => norm_add_le_of_le (b ξ) (b' ξ), fun s p => by
      simp only [Pi.mul_apply, e s p, e' s p, ← exp_add, arch, Pi.add_apply, add_mul,
        integral_add (dom_k0.integrable_mul m b p) (dom_k0.integrable_mul m' b' p)]; ring_nf⟩

theorem gamma_mem {κ : ℂ} (h : 0 ≤ κ.re) : (fun s => Gammaℝ (s + κ)) ∈ archFactors := by
  obtain ⟨B, e⟩ := factorAtInfinity_exp h
  have n := Gamma_ne_zero_of_re_pos (s := (1 + κ) / 2) (by simp; linarith)
  refine ⟨decay κ, 1, -B - log Real.pi / 2, B - log Real.pi * κ / 2 + log (Gamma ((1 + κ) / 2)), measurable_decay, norm_decay h, fun s p => ?_⟩
  rw [show arch k0 (decay κ) s = arch k0 (fun ξ => exp (-κ * ξ)) s from setIntegral_congr_fun measurableSet_Ioi fun ξ h => by simp [decay, abs_of_pos h.out]]
  beta_reduce
  rw [Gammaℝ_def, cpow_def_of_ne_zero (by simp), show log Real.pi * (-(s + κ) / 2) = (s - 1) * B + (-B - log Real.pi / 2) * s + (B - log Real.pi * κ / 2) by ring]
  simp only [exp_add, ← factorAtInfinity_eq, e s p, exp_log n]; field_simp

theorem exists_completes (h : ψ.IsXi m 0 Λ) : ∃ a, Completes a m Λ ∧ ∀ n : ℕ, vonMangoldt n * a (Real.log n) = ψ.mangoldt n := by
  classical
  obtain ⟨c, d, B, A, mc, b, e⟩ := archFactors.prod_mem (t := .univ) fun (v : InfinitePlace K) _ => archFactors.prod_mem (t := .range v.mult)
    fun (i : ℕ) _ => gamma_mem (κ := ψ.shift v + i) (add_nonneg (ψ.shift_re v) (by simp))
  let a ξ := if ξ ∈ range fun n : ℕ => Real.log n then ψ.mangoldt ⌊Real.exp ξ⌋₊ / vonMangoldt ⌊Real.exp ξ⌋₊ else c ξ
  have few : {ξ | c ξ ≠ a ξ}.Countable := (countable_range fun n : ℕ => Real.log n).mono fun ξ => not_imp_comm.1 fun h => (ite_eq_right h).symm
  have terms (n : ℕ) : vonMangoldt n * a (Real.log n) = ψ.mangoldt n := by
    by_cases z : vonMangoldt n = 0
    · simpa [z, eq_comm] using ψ.norm_mangoldt n
    simp only [a, mem_range_self, ite_true]
    rw [Real.exp_log (mod_cast (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 z).pos), Nat.floor_natCast, mul_div_cancel₀ _ (mod_cast z)]
  refine ⟨a, ⟨mc.measurable_of_countable_ne few, ⟨max (finrank ℚ K) d, fun ξ => ?_⟩, h.entire, fun z => ?_, h.symm,
    B + Real.log ψ.level / 2, A, fun s l => ?_⟩, terms⟩
  · simp only [a]; split_ifs
    · rw [norm_div, Complex.norm_of_nonneg vonMangoldt_nonneg]
      exact le_max_of_le_left (div_le_of_le_mul₀ vonMangoldt_nonneg (by simp) ((ψ.norm_mangoldt _).trans_eq (mul_comm ..)))
    · exact le_max_of_le_right (b ξ)
  · obtain ⟨E, k, e⟩ := h.exists_E
    exact k.at_one (by simpa [z] using e 1)
  have e₁ : logCoeff a = ψ.logCoeff := funext fun n => by
    obtain z | ⟨x, k⟩ := (HeckeCharacters₂.powers K n).eq_empty_or_nonempty <;> rw [logCoeff, ofReal_div, div_mul_eq_mul_div, terms, Hecke.mangoldt, LSeries.logMul]
    · simp [Hecke.logCoeff, z]
    have q : IsPrimePow n := HeckeCharacters₂.mem_powers.1 k ▸ (HeckeCharacters₂.isPrimePow_absNorm x.1).pow x.2.ne_zero
    rw [← natCast_log, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (Real.log_pos (mod_cast q.one_lt)).ne')]
  have e₂ : arch k0 a s = arch k0 c s := integral_congr_ae ((few.ae_notMem _).mono fun ξ h => by simp only [not_not.1 h])
  have e₃ : ψ.gamma s = _ := Eq.trans (by simp [Hecke.gamma, Hecke.gammaAt]) (e s (one_pos.trans l))
  simp only [h.eq l, ψ.series_eq_exp l, Hecke.factor, logLocalFactorProduct, e₁, e₂, e₃, ofReal_zero, zero_mul, sub_zero, ← exp_add]; congr 2; ring

theorem exists_xi_step : ∃ C ≥ (0 : ℝ), ∀ {K : Type} [Field K] [NumberField K] {m Λ}, (1 : Hecke K).IsXi m 0 Λ → ∀ x ≥ (2 : ℝ),
    ‖Λ (x + 2)‖ ≤ Real.exp (finrank ℚ K * (C + Real.log (rootDiscr K) + Real.log x)) * ‖Λ x‖ := by
  obtain ⟨C, p, near⟩ := Hecke.series_near
  refine ⟨2 * C + 5, by positivity, fun {K} _ _ m Λ h x l => ?_⟩
  have x₀ : 0 < x := by linarith
  have n : (1 : ℝ) ≤ finrank ℚ K := mod_cast finrank_pos
  have h₁ : ‖(((x + 2) * (x + 2 - 1)) ^ m : ℂ)‖ ≤ Real.exp (5 * finrank ℚ K) * ‖((x * (x - 1)) ^ m : ℂ)‖ := by
    grw [← Real.add_one_le_exp, ← n]
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · simp
    norm_cast; rw [Real.norm_of_nonneg, Real.norm_of_nonneg] <;> push_cast <;> nlinarith
  have h₂ : ‖exp (Real.log (1 : Hecke K).level / 2 * (x + 2))‖ = Real.exp (finrank ℚ K * Real.log (rootDiscr K)) * ‖exp (Real.log (1 : Hecke K).level / 2 * x)‖ := by
    have : finrank ℚ K * Real.log (rootDiscr K) = Real.log (1 : Hecke K).level := by
      rw [rootDiscr_def, Real.log_rpow (by simp [discr_ne_zero])]; simp [Hecke.level, finrank_pos.ne']
    rw [this]; generalize Real.log _ = y; simp [norm_exp, ← Real.exp_add]; ring
  have h₃ : ‖(1 : Hecke K).gamma (x + 2)‖ ≤ Real.exp (finrank ℚ K * Real.log x) * ‖(1 : Hecke K).gamma x‖ := by
    simp only [Hecke.gamma, Hecke.gammaAt, norm_prod]
    calc _ ≤ ∏ v : InfinitePlace K, ∏ i ∈ .range v.mult, x * ‖Gammaℝ (x + ((1 : Hecke K).shift v + i))‖ := by
          gcongr with v _ i k
          have : (i : ℝ) ≤ 1 := by have := Finset.mem_range.1 k; unfold InfinitePlace.mult at this; split_ifs at this <;> norm_cast <;> omega
          rw [add_right_comm, show x + ((1 : Hecke K).shift v + i) = (x + i : ℝ) by simp [Hecke.shift, Hecke.order],
            Gammaℝ_add_two (ofReal_ne_zero.2 (by positivity)), div_div, mul_div_assoc, norm_mul, mul_comm]
          gcongr; norm_cast; rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]; nlinarith [Real.two_le_pi]
      _ = _ := by simp [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, Real.exp_nat_mul, Real.exp_log x₀]
  have h₄ := (near (1 : Hecke K) (x + 2) (by simp; linarith)).1.trans (le_mul_of_one_le_right (by positivity) (near (1 : Hecke K) x (by simp; linarith)).2)
  rw [h.eq (by simp; linarith), h.eq (by simp; linarith)]
  simp only [ofReal_zero, zero_mul, sub_zero, Hecke.factor, norm_mul]
  grw [h₁, h₂, h₃, h₄]
  rw [show finrank ℚ K * (2 * C + 5 + Real.log (rootDiscr K) + Real.log x) =
    C * finrank ℚ K + C * finrank ℚ K + 5 * finrank ℚ K + finrank ℚ K * Real.log (rootDiscr K) + finrank ℚ K * Real.log x by ring]
  simp only [Real.exp_add]; exact le_of_eq (by ring)

theorem sum_zeros_le {n : ℝ → ℕ} (h : LFun.Sparse fun t => n t) {y c : ℝ} (l : 2 < y)
    (le : ‖product (fun t => n t) (-I * y)‖ ≤ Real.exp c * ‖product (fun t => n t) (-I * (y - 2 : ℝ))‖) (T : Finset ℝ) : ∑ t ∈ T, n t * (y / (y ^ 2 + t ^ 2)) ≤ c := by
  have p : 0 < y - 2 := sub_pos.2 l
  have q : 0 < y := by linarith
  simp only [fun x (p : 0 < x) => LFun.Sparse.product_eq_exp (n := fun t => n t) (u := -I * (x : ℝ)) h (by simp [p.ne']), p, q, norm_exp, ← Real.exp_add,
    Real.exp_le_exp, Int.cast_natCast, ← sub_le_iff_le_add] at le
  have S (x : ℝ) := hasSum_re (h.summable_mul small_logElem (-I * x)).hasSum
  have re {x : ℝ} (p : 0 < x) t : (logElem t (-I * x)).re = (Real.log (x ^ 2 + t ^ 2) - Real.log (t ^ 2)) / 2 := by
    obtain rfl | z := eq_or_ne t 0
    · simp [logElem, lin, log_re]
    rw [← Real.log_div (by positivity) (by positivity), ← Real.log_sqrt (by positivity)]
    simp [logElem, lin, log_re, z, norm_def, normSq_apply, -Real.sqrt_div']; congr 2; field_simp; ring
  have key t : n t * (y / (y ^ 2 + t ^ 2)) ≤ (n t * logElem t (-I * y)).re - (n t * logElem t (-I * (y - 2 : ℝ))).re := by
    rw [← ofReal_natCast, re_ofReal_mul, re_ofReal_mul, ← mul_sub, re p, re q]; gcongr
    have := Real.log_le_sub_one_of_pos (x := ((y - 2) ^ 2 + t ^ 2) / (y ^ 2 + t ^ 2)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    suffices ((y - 2) ^ 2 + t ^ 2) / (y ^ 2 + t ^ 2) + 2 * (y / (y ^ 2 + t ^ 2)) ≤ 1 by linarith
    field_simp; linarith
  exact (Finset.sum_le_sum fun t _ => key t).trans ((sum_le_hasSum T (fun t _ => le_trans (by positivity) (key t)) ((S y).sub (S (y - 2)))).trans le)

theorem exists_zeros_le : ∃ C ≥ (0 : ℝ), ∀ {K : Type} [Field K] [NumberField K] {m Λ} {n : ℝ → ℕ}, (1 : Hecke K).IsXi m 0 Λ → (LFun.Sparse fun t => n t) →
    (∃ c > 0, ∀ x > (0 : ℝ), ‖product (fun t => n t) (up x)‖ = c * ‖Λ x‖) → ∀ y ≥ 4, ∀ T : Finset ℝ,
      ∑ t ∈ T, n t * (y / (y ^ 2 + t ^ 2)) ≤ finrank ℚ K * (C + Real.log (rootDiscr K) + Real.log y) := by
  obtain ⟨C, p, step⟩ := exists_xi_step
  refine ⟨C, p, fun {K} _ _ m Λ n h s ⟨c, q, e⟩ y l => sum_zeros_le s (by linarith) ?_⟩
  rw [show -I * y = up (y - 3 / 2 + 2 : ℝ) by simp [up]; ring, show -I * (y - 2 : ℝ) = up (y - 3 / 2 : ℝ) by simp [up]; ring,
    e _ (by linarith), e _ (by linarith), mul_left_comm, ofReal_add]
  gcongr c * ?_
  refine (step h _ (by linarith)).trans ?_
  gcongr <;> linarith

end GaussianFoundations.Motives.Conductors
