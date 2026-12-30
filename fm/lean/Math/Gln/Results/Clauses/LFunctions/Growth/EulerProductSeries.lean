import Gln.Results.Clauses.LFunctions.Growth.AnalyticSteps
import Gln.Results.Clauses.LFunctions.Growth.DivisorBound

set_option autoImplicit false

open Complex Filter Asymptotics ArithmeticFunction
open scoped LSeries.notation

namespace MainClauses.ArithmeticGeometry.Growth

theorem split_root {d : ℕ} (β : Multiset ℂ) (hd : β.card ≤ d + 1) (h : ∀ z ∈ β, ‖z‖ ≤ 1) :
    ∃ (z : ℂ) (γ : Multiset ℂ), ‖z‖ ≤ 1 ∧ (γ.card ≤ d ∧ ∀ w ∈ γ, ‖w‖ ≤ 1) ∧ β.sum = z + γ.sum ∧
      ∀ x : ℂ, (β.map fun w => 1 - w * x).prod = (1 - z * x) * (γ.map fun w => 1 - w * x).prod := by
  induction β using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp, by simp, by simp⟩
  | cons z γ _ =>
    exact ⟨z, γ, h z (by simp), ⟨by simpa using hd, fun w hw => h w (by simp [hw])⟩, by simp, by simp⟩

theorem convolution_bound {χ a : ℕ → ℂ} (hχ : ∀ n, ‖χ n‖ ≤ 1)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ C * (n : ℝ) ^ ε) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → ‖(χ ⍟ a) n‖ ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, h⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨D, hD, h'⟩ := divisor_bound (half_pos hε)
  refine ⟨D * C, mul_nonneg hD hC, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (χ ⍟ a) n = ∑ i ∈ n.divisors, χ (n / i) * a i := by
    rw [LSeries.convolution_def]
    exact Nat.sum_divisorsAntidiagonal' fun i j => χ i * a j
  rw [e]
  calc _ ≤ ∑ _i ∈ n.divisors, C * (n : ℝ) ^ (ε / 2) := by
        refine norm_sum_le_of_le _ fun i hi => ?_
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hχ _)).trans ((h i (Nat.pos_of_mem_divisors hi).ne').trans ?_)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.divisor_le hi) (half_pos hε).le) hC
    _ = n.divisors.card * (C * (n : ℝ) ^ (ε / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D * (n : ℝ) ^ (ε / 2) * (C * (n : ℝ) ^ (ε / 2)) := mul_le_mul_of_nonneg_right (h' n hn) (by positivity)
    _ = D * C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hn0, add_halves]

theorem series_aux (d : ℕ) : ∀ β : Nat.Primes → Multiset ℂ, (∀ p, (β p).card ≤ d ∧ ∀ z ∈ β p, ‖z‖ ≤ 1) → ∃ a b : ℕ → ℂ,
    a 1 = 1 ∧ (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ C * (n : ℝ) ^ ε) ∧
    (∀ n, ¬IsPrimePow n → b n = 0) ∧ (∀ n, ‖b n‖ ≤ d) ∧
    (∀ p : Nat.Primes, a p = (β p).sum ∧ b p = (β p).sum) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ LSeriesSummable b s ∧ LSeries a s = exp (LSeries b s) ∧
      HasProd (fun p : Nat.Primes => (((β p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod)⁻¹) (LSeries a s) := by
  induction d with
  | zero =>
    intro β hβ
    have h0 : ∀ p, β p = 0 := fun p => Multiset.card_eq_zero.mp (Nat.le_zero.mp (hβ p).1)
    have hδ : ∀ n, ‖LSeries.delta n‖ ≤ 1 := fun n => by
      simp only [LSeries.delta]
      split_ifs <;> simp
    refine ⟨LSeries.delta, 0, by simp [LSeries.delta], fun ε hε => ⟨1, zero_le_one, fun n hn => ?_⟩, by simp, by simp,
      fun p => by simp [h0, LSeries.delta, p.prop.ne_one], fun s hs => ⟨?_, LSeriesSummable_zero, ?_, ?_⟩⟩
    · rw [one_mul]
      exact (hδ n).trans (Real.one_le_rpow (by exact_mod_cast Nat.pos_of_ne_zero hn) hε.le)
    · exact LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hδ n) hs
    · simp [LSeries_delta]
    · simp [LSeries_delta, h0, hasProd_one]
  | succ d ih =>
    intro β hβ
    choose z γ hz hγ hsum hprod using fun p => split_root (β p) (hβ p).1 (hβ p).2
    obtain ⟨a, b, a1, ha, hb0, hb, hp, hs⟩ := ih γ hγ
    obtain ⟨χ, hχz, hχ⟩ := exists_completelyMultiplicative z hz
    refine ⟨⇑χ ⍟ a, (fun n => χ n * Λ n / Real.log n) + b, ?_, convolution_bound hχ ha, fun n hn => ?_, fun n => ?_,
      fun p => ⟨?_, ?_⟩, fun s h1 => ?_⟩
    · simp [LSeries.convolution_def, a1]
    · simp [hb0 n hn, vonMangoldt_eq_zero_iff.mpr hn]
    · have h1 := norm_logCoeff_le χ hχ n
      have h2 := hb n
      have h3 := norm_add_le (χ n * Λ n / Real.log n) (b n)
      show ‖χ n * Λ n / Real.log n + b n‖ ≤ _
      rw [Nat.cast_succ]
      linarith
    · have e : (⇑χ ⍟ a) p = ∑ i ∈ (p : ℕ).divisors, χ (p / i) * a i := by
        rw [LSeries.convolution_def]
        exact Nat.sum_divisorsAntidiagonal' fun i j => χ i * a j
      rw [e, p.prop.sum_divisors, Nat.div_self p.prop.pos, Nat.div_one, map_one, a1, hχz, (hp p).1, hsum]
      ring
    · have h0 : ((Real.log (p : ℕ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr p.prop.log_ne_zero
      show χ p * Λ p / Real.log (p : ℕ) + b p = _
      rw [vonMangoldt_apply_prime p.prop, mul_div_cancel_right₀ _ h0, hχz, (hp p).2, hsum]
    · obtain ⟨s1, s2, s3, s4⟩ := hs s h1
      obtain ⟨t3, t4⟩ := degree_one χ hχ h1
      have t1 : LSeriesSummable χ s := LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hχ n) h1
      have t2 : LSeriesSummable (fun n => χ n * Λ n / Real.log n) s :=
        LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_logCoeff_le χ hχ n) h1
      refine ⟨t1.convolution s1, t2.add s2, ?_, ?_⟩
      · rw [LSeries_convolution' t1 s1, LSeries_add t2 s2, exp_add, ← t3, ← s3]
      · rw [LSeries_convolution' t1 s1]
        have := t4.mul s4
        simpa only [hprod, mul_inv, hχz] using this

theorem series : St_series := by
  intro d β hβ
  obtain ⟨a, b, a1, ha, h⟩ := series_aux d β hβ
  refine ⟨a, b, a1, fun ε hε => ?_, h⟩
  obtain ⟨C, -, hC⟩ := ha ε hε
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  exact hC n hn

end MainClauses.ArithmeticGeometry.Growth
