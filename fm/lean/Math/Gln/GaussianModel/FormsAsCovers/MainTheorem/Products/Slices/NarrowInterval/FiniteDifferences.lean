import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic

namespace FormsAsCovers.Summit.Products.Narrow
open Finset

variable {u : ℕ → ℝ} {ε : ℝ} {L n s : ℕ}

theorem abs_diff_le (h : ∀ j, j + n ≤ L → |(fwdDiff 1)^[n] u j| ≤ ε) (k j) (l : j + (n + k) ≤ L) : |(fwdDiff 1)^[n + k] u j| ≤ 2 ^ k * ε := by
  induction k generalizing j with
  | zero => simpa using h j l
  | succ k ih =>
    rw [← add_assoc, Function.iterate_succ_apply', fwdDiff]
    exact (abs_sub ..).trans (by linear_combination ih (j + 1) (by omega) + ih j (by omega))

theorem abs_le_of_diff {m} (b : m ≤ L + 1) (l : s + n ≤ m) (h : ∀ j, j + n < m → |(fwdDiff 1)^[n] u j| ≤ ε) (k : ∀ j < n, |u (s + j)| ≤ ε) :
    ∀ j < m, |u j| ≤ (4 * L + 1) ^ n * ε := by
  induction n generalizing u ε m with
  | zero => simpa using h
  | succ n ih =>
    have first : |u s| ≤ ε := k 0 n.succ_pos
    have z := (abs_nonneg _).trans first
    have step := ih (u := fwdDiff 1 u) (ε := 2 * ε) (m := m - 1) (by omega) (by omega) (fun j l => (h j (by omega)).trans (by linarith)) fun j l =>
      (abs_sub ..).trans (by linarith [k j (by omega), show |u (s + j + 1)| ≤ ε from k (j + 1) (by omega)])
    have far j (l : j < m) : |u j - u 0| ≤ L * ((4 * L + 1) ^ n * (2 * ε)) := by
      rw [← sum_range_sub]
      refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun i k => step i (by have := mem_range.1 k; omega)).trans ?_)
      rw [card_range, nsmul_eq_mul]; gcongr; omega
    intro j i
    have a := far j i; have b := far s (by omega)
    have : ε ≤ (4 * L + 1) ^ n * ε := le_mul_of_one_le_left z (one_le_pow₀ (by simp))
    rw [abs_le] at a b first ⊢; rw [pow_succ]; constructor <;> linarith

end FormsAsCovers.Summit.Products.Narrow
