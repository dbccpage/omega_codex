import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic

namespace FormsAsCovers.Summit.Prime.Split

open Finset Filter

theorem sum_shift_le {f : ℕ → ℝ} {m : ℝ} (h : ∀ n, f n ∈ Set.Icc 0 m) (T c : ℕ) : ∑ t ∈ range T, f (t + c) ≤ ∑ t ∈ range T, f t + c * m := by
  have a := sum_range_add f c T
  rw [add_comm c, sum_range_add] at a
  have b : ∑ x ∈ range c, f (T + x) ≤ c * m := by simpa using sum_le_sum fun x (_ : x ∈ range c) => (h (T + x)).2
  simp only [add_comm c] at a
  linarith [sum_nonneg fun x (_ : x ∈ range c) => (h x).1]

theorem eventually_flat (k : ℕ) (two : 1 ≤ k) {μ : ℝ} (pos : 0 < μ) : ∀ᶠ T : ℕ in atTop, ∀ (F : ℕ → ℕ → ℝ) (m : ℝ), (∀ t l, t + l ≤ T → F t l ∈ Set.Icc 0 m) →
    ∃ t, ∃ l > 0, t + k * l ≤ T ∧ ∑ i ∈ range k, (F (t + i * l) l - F t (k * l)) ≤ μ * m := by
  obtain ⟨n, n0, hn⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop (2 * k : ℝ))).exists
  obtain ⟨S, S0, hS⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop (2 * (k * k ^ n) : ℝ))).exists
  filter_upwards [eventually_ge_atTop (S + k ^ n)] with T big F m h
  have m0 : 0 ≤ m := (h 0 0 (by simp)).1.trans (h 0 0 (by simp)).2
  let G (l t : ℕ) := if t + l ≤ T then F t l else 0
  have mem (l t) : G l t ∈ Set.Icc 0 m := by simp only [G]; split_ifs with c; exacts [h _ _ c, ⟨le_rfl, m0⟩]
  by_contra! no
  let f (j : ℕ) := ∑ t ∈ range S, G (k ^ j) t
  have key (j) (lt : j ∈ range n) : S * (μ * m) < k * (f j - f (j + 1)) + k * k ^ n * m := by
    have le : k * k ^ j ≤ k ^ n := pow_succ' k j ▸ Nat.pow_le_pow_right two (mem_range.1 lt)
    have each (t) (l : t ∈ range S) : μ * m < ∑ i ∈ range k, (G (k ^ j) (t + i * k ^ j) - G (k ^ (j + 1)) t) := by
      have := mem_range.1 l
      refine (no t (k ^ j) (by positivity) (by omega)).trans_eq (sum_congr rfl fun i c => ?_)
      have : i * k ^ j + k ^ j ≤ k * k ^ j := Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ (mem_range.1 c)
      simp only [G, pow_succ', show t + i * k ^ j + k ^ j ≤ T by omega, show t + k * k ^ j ≤ T by omega, ↓reduceIte]
    calc S * (μ * m) < _ := by simpa only [sum_const, card_range, nsmul_eq_mul] using sum_lt_sum_of_nonempty (nonempty_range_iff.2 S0.ne') each
      _ ≤ ∑ _ ∈ range k, (f j - f (j + 1) + k ^ n * m) := sum_comm.trans_le <| sum_le_sum fun i c => by
        have : ((i * k ^ j : ℕ) : ℝ) ≤ k ^ n := mod_cast (Nat.mul_le_mul_right _ (mem_range.1 c).le).trans le
        grw [sum_sub_distrib, sum_shift_le (mem _), this]; simp only [f]; linarith
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  have all := sum_lt_sum_of_nonempty (nonempty_range_iff.2 n0.ne') key
  rw [sum_add_distrib, ← mul_sum _ (fun j => f j - f (j + 1)), sum_range_sub'] at all
  simp only [sum_const, card_range, nsmul_eq_mul] at all
  have a : f 0 ≤ S * m := by simpa [f] using sum_le_sum fun t (_ : t ∈ range S) => (mem 1 t).2
  have b : 0 ≤ f n := sum_nonneg fun _ _ => (mem ..).1
  refine all.not_ge ?_
  linear_combination (k : ℝ) * a + (k : ℝ) * b + (S : ℝ) * m / 2 * hn + (n : ℝ) * m / 2 * hS

end FormsAsCovers.Summit.Prime.Split
