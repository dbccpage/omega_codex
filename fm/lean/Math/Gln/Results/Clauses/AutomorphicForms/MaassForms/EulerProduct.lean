import Gln.Results.Clauses.AutomorphicForms.MaassForms.IntermediateStatements

set_option autoImplicit false

open Complex

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic

theorem s_series : St_series := by
  intro N χ b b0 b1 hb hr
  have mul : ∀ {m n : ℕ}, m.Coprime n → b (m * n) = b m * b n := fun {m n} h => by
    rw [hb, h.gcd_eq_one]
    simp
  have step : ∀ p : ℕ, p.Prime → ∀ j, b (p ^ (j + 2)) = b p * b (p ^ (j + 1)) - χ p * b (p ^ j) := fun p hp j => by
    rw [hb, Nat.gcd_eq_left (dvd_pow_self p j.succ_ne_zero), hp.sum_divisors, show p * p ^ (j + 1) = p ^ 2 * p ^ j by ring,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos 2), show p ^ 2 * p ^ j = p ^ (j + 2) by ring]
    simp
  have pw : ∀ p : ℕ, p.Prime → ∀ j : ℕ, ‖b (p ^ j)‖ ≤ j + 1 := fun p hp => by
    obtain ⟨x, y, hx, hy, hs, hm⟩ := hr p hp
    have h1 : ∀ j, b (p ^ (j + 1)) = x * b (p ^ j) + y ^ (j + 1) := fun j => by
      induction j with
      | zero => simp [b1, hs]
      | succ j ih =>
        rw [step p hp, ← hs, ← hm]
        linear_combination y * ih
    intro j
    induction j with
    | zero => simp [b1]
    | succ j ih =>
      have h2 : ‖x‖ * ‖b (p ^ j)‖ ≤ ‖b (p ^ j)‖ := mul_le_of_le_one_left (norm_nonneg _) hx
      have h3 : ‖y‖ ^ (j + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
      have h4 := norm_add_le (x * b (p ^ j)) (y ^ (j + 1))
      rw [norm_mul, norm_pow] at h4
      rw [h1]
      push_cast
      linarith
  have bound : ∀ n, ‖b n‖ ≤ n.divisors.card := fun n => by
    induction n using Nat.recOnPosPrimePosCoprime with
    | prime_pow p j hp _ =>
      rw [Nat.divisors_prime_pow hp]
      simpa using pw p hp j
    | zero => simp [b0]
    | one => simp [b1]
    | coprime m n _ _ h hm hn =>
      rw [mul h, h.card_divisors_mul, norm_mul, Nat.cast_mul]
      exact mul_le_mul hm hn (norm_nonneg _) (Nat.cast_nonneg _)
  refine ⟨bound, fun s hs => ?_⟩
  have h1 : LSeriesSummable 1 s := LSeriesSummable_one_iff.2 hs
  have hn : Summable fun n => ‖LSeries.term b s n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => LSeries.norm_term_le s ?_)
      (summable_norm_iff.2 (h1.convolution h1))
    rw [LSeries.convolution_def]
    simpa [← Nat.map_div_right_divisors] using bound n
  have hS : LSeriesSummable b s := hn.of_norm
  refine ⟨hS, ?_⟩
  have tm : ∀ n, LSeries.term b s n = b n * (n : ℂ) ^ (-s) := fun n => LSeries.term_def₀ b0 s n
  have E := EulerProduct.eulerProduct_hasProd (f := LSeries.term b s) (by simp [b1])
    (fun {m n} h => by rw [tm, tm, tm, mul h, Nat.cast_mul, natCast_mul_natCast_cpow]; ring) hn (by simp)
  rw [LSeries]
  convert E using 2 with p
  obtain ⟨p, hp⟩ := p
  have pc : ∀ j : ℕ, ((p ^ j : ℕ) : ℂ) ^ (-s) = ((p : ℂ) ^ (-s)) ^ j := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]
  have s0 : Summable fun j : ℕ => LSeries.term b s (p ^ j) := Summable.comp_injective hS (Nat.pow_right_injective hp.two_le)
  change (1 - b p * (p : ℂ) ^ (-s) + χ p * ((p : ℂ) ^ (-s)) ^ 2)⁻¹ = ∑' j : ℕ, LSeries.term b s (p ^ j)
  simp only [tm, pc] at s0 ⊢
  generalize (p : ℂ) ^ (-s) = X at s0 ⊢
  have s1 := (summable_nat_add_iff 1).2 s0
  have e0 := s0.tsum_eq_zero_add
  have e1 := s1.tsum_eq_zero_add
  have e2 : ∑' j : ℕ, b (p ^ (j + 1 + 1)) * X ^ (j + 1 + 1) =
      b p * X * ∑' j : ℕ, b (p ^ (j + 1)) * X ^ (j + 1) - χ p * X ^ 2 * ∑' j : ℕ, b (p ^ j) * X ^ j := by
    refine (HasSum.tsum_eq ?_)
    convert (s1.hasSum.mul_left (b p * X)).sub (s0.hasSum.mul_left (χ p * X ^ 2)) using 2 with j
    rw [step p hp j]
    ring
  simp only [pow_zero, b1, zero_add, pow_one, mul_one] at e0 e1
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination (1 - b p * X) * e0 + e1 + e2

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
