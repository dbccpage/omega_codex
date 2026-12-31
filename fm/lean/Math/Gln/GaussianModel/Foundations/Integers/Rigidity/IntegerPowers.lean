import Mathlib

namespace GaussianFoundations.Integers.Rigid
open Filter Topology Finset

private def diff (M : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f x
  | k + 1, x => diff M f k (x + M) - diff M f k x

variable {M : ℝ}

private theorem hasDerivAt_diff (m : 0 < M) (a : ℝ) : ∀ k, ∀ x > 0, HasDerivAt (diff M (· ^ a) k) (a * diff M (· ^ (a - 1)) k x) x
  | 0, _, p => Real.hasDerivAt_rpow_const (.inl p.ne')
  | k + 1, x, p => (((hasDerivAt_diff m a k _ (add_pos p m)).comp_add_const x M).sub (hasDerivAt_diff m a k x p)).congr_deriv (mul_sub ..).symm

private theorem diff_eq (m : 0 < M) (k : ℕ) : ∀ a : ℝ, ∀ x > 0, ∃ y ≥ x, diff M (· ^ a) k x = (∏ j ∈ range k, M * (a - j)) * y ^ (a - k) := by
  induction k with
  | zero => exact fun a x _ => ⟨x, le_rfl, by simp [diff]⟩
  | succ k ih =>
    intro a x p
    have d := hasDerivAt_diff m a k
    obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_of_pos_right x m)
      (fun z h => (d z (p.trans_le h.1)).continuousAt.continuousWithinAt) fun z h => d z (p.trans h.1)
    obtain ⟨y, l, h⟩ := ih (a - 1) z (p.trans hz.1)
    refine ⟨y, hz.1.le.trans l, ?_⟩
    rw [add_sub_cancel_left, eq_div_iff m.ne'] at e
    simp only [diff, ← e, h, prod_range_succ', Nat.cast_succ, sub_add_eq_sub_sub_swap, Nat.cast_zero]; ring

theorem exists_nat_of_rpow {a : ℝ} (h : ∀ᶠ p : Nat.Primes in cofinite, ∃ n : ℕ, (p : ℝ) ^ a = n) : ∃ n : ℕ, a = n := by
  obtain ⟨M, m, big⟩ : ∃ M : ℕ, 0 < M ∧ ∀ p : Nat.Primes, ¬p.1 ∣ M → ∃ n : ℕ, (p : ℝ) ^ a = n :=
    ⟨∏ p ∈ (eventually_cofinite.1 h).toFinset, p.1, prod_pos fun p _ => p.2.pos, fun p => Not.imp_symm fun n => dvd_prod_of_mem _ (by simpa using n)⟩
  have int (n : ℕ) : n ≠ 0 → n.Coprime M → ∃ k : ℕ, (n : ℝ) ^ a = k := by
    induction n using induction_on_primes with
    | zero => simp
    | one => exact fun _ _ => ⟨1, by simp⟩
    | prime_mul p n pr ih =>
      intro ne c
      obtain ⟨k, e⟩ := ih (right_ne_zero_of_mul ne) c.coprime_mul_left
      obtain ⟨j, e' : (p : ℝ) ^ a = j⟩ := big ⟨p, pr⟩ (pr.coprime_iff_not_dvd.1 c.coprime_mul_right)
      exact ⟨j * k, by simp [Real.mul_rpow, e, e']⟩
  have ints k (n : ℕ) : ∃ j : ℤ, diff M (· ^ a) k (n * M + 1) = j := by
    induction k generalizing n with
    | zero => obtain ⟨k, e⟩ := int (n * M + 1) (by simp) (by simp); exact ⟨k, by simpa [diff] using e⟩
    | succ k ih =>
      obtain ⟨⟨i, e⟩, j, e'⟩ := And.intro (ih (n + 1)) (ih n)
      exact ⟨i - j, by push_cast [diff, ← e, ← e']; ring_nf⟩
  by_contra! ne
  have m' : (0 : ℝ) < M := Nat.cast_pos.2 m
  obtain ⟨k, l⟩ := exists_nat_gt a
  choose y ge e using fun n : ℕ => diff_eq m' k a (n * M + 1) (by positivity)
  have t := (((tendsto_rpow_neg_atTop (sub_pos.2 l)).comp (tendsto_atTop_mono ge (tendsto_atTop_add_const_right _ 1
    (tendsto_natCast_atTop_atTop.atTop_mul_const m')))).const_mul (∏ j ∈ range k, M * (a - j))).abs
  obtain ⟨n, small⟩ := (t.eventually_lt_const (u := 1) (by simp)).exists
  obtain ⟨j, h⟩ := ints k n
  rw [Function.comp, neg_sub, ← e, h] at small
  rw [Int.abs_lt_one_iff.1 (show |j| < 1 from mod_cast small), e, Int.cast_zero] at h
  exact mul_ne_zero (prod_ne_zero_iff.2 fun j _ => mul_ne_zero m'.ne' (sub_ne_zero.2 (ne j)))
    (Real.rpow_pos_of_pos (lt_of_lt_of_le (by positivity) (ge n)) _).ne' h

end GaussianFoundations.Integers.Rigid
