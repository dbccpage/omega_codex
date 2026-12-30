import Mathlib

namespace GaussianFoundations.Lines.Special
open Finset

theorem sum_cubic (f : ℝ → ℝ) (n : ℕ) (h : ∀ y, f y = f 0 + (f 1 - f 0) * y + (f 2 - 2 * f 1 + f 0) * (y * (y - 1) / 2) +
    (f 3 - 3 * f 2 + 3 * f 1 - f 0) * (y * (y - 1) * (y - 2) / 6) := by intro; ring) :
    ∑ y ∈ range n, f y = f 0 * n + (f 1 - f 0) * (n * (n - 1) / 2) + (f 2 - 2 * f 1 + f 0) * (n * (n - 1) * (n - 2) / 6) +
      (f 3 - 3 * f 2 + 3 * f 1 - f 0) * (n * (n - 1) * (n - 2) * (n - 3) / 24) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, h n]; push_cast; ring

theorem sum_linear (f : ℝ → ℝ) (n : ℕ) (h : ∀ y, f y = f 0 + (f 1 - f 0) * y := by intro; ring) :
    ∑ y ∈ range n, f y = f 0 * n + (f 1 - f 0) * (n * (n - 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, h n]; push_cast; ring

theorem sum_posPart_le (n : ℕ) (f : ℝ) : ∑ r ∈ range n, max (f - r) 0 ≤ (f + 1 / 2) ^ 2 / 2 := by
  induction n generalizing f with
  | zero => simp; positivity
  | succ n ih =>
    rcases le_total f 0 with h | h
    · rw [sum_eq_zero fun r _ => max_eq_right (by linarith [r.cast_nonneg (α := ℝ)])]; positivity
    · simp only [sum_range_succ', Nat.cast_succ, sub_add_eq_sub_sub_swap, Nat.cast_zero, sub_zero, max_eq_left h]
      linarith [ih (f - 1)]

theorem bogomolov {q : ℝ} {n : ℕ} (hq : 47 ≤ q) (hn : (n : ℝ) = 10 ^ 8) :
    q ^ 2 * ∑ y ∈ range n, (q * n - q / 2 * y) ^ 2 / 2 * (y + 1 / 2) +
    q ^ 2 * ∑ y ∈ range n, ∑ r ∈ range (n - y), (n - y) * (q ^ 2 * n - r - q * (q * n - (r + 1) - q / 2 * (y + 1) - q / 2 * (n - y) / 2)) +
    ∑ y ∈ range n, (n - y) * ((q ^ 2 * n - q * (q * (n - 2) - 1 - 1 - q / 2 * (y + 1) - q / 2 * (n - y) / 2) + 1 / 2) ^ 2 / 2) <
      (q ^ 2 * n) ^ 2 / 2 * (n ^ 2 / 2) := by
  let g (y r : ℝ) := (n - y) * (q ^ 2 * n - r - q * (q * n - (r + 1) - q / 2 * (y + 1) - q / 2 * (n - y) / 2))
  have h (y) (hy : y ∈ range n) : ∑ r ∈ range (n - y), g y r = g y 0 * (n - y) + (g y 1 - g y 0) * ((n - y) * (n - y - 1) / 2) := by
    rw [sum_linear (g y) _ (by intro; simp only [g]; ring), Nat.cast_sub (mem_range.1 hy).le]
  rw [sum_congr rfl h, sum_cubic (fun y => (q * n - q / 2 * y) ^ 2 / 2 * (y + 1 / 2)) n,
    sum_cubic (fun y => g y 0 * (n - y) + (g y 1 - g y 0) * ((n - y) * (n - y - 1) / 2)) n (by intro; simp only [g]; ring),
    sum_cubic (fun y => (n - y) * ((q ^ 2 * n - q * (q * (n - 2) - 1 - 1 - q / 2 * (y + 1) - q / 2 * (n - y) / 2) + 1 / 2) ^ 2 / 2)) n]
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hq
  simp only [g, hn]
  rw [← sub_pos]; ring_nf; positivity

end GaussianFoundations.Lines.Special
