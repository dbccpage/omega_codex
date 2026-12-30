import Mathlib

open Filter Topology Finset

namespace FontaineMazurTheory.Weil

noncomputable def elementary (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (∑ i ∈ range (k + 1), (-1) ^ i * p (i + 1) * elementary p (k - i)) / (k + 1)

variable {p q : ℕ → ℝ}

@[simp] theorem elementary_zero (p : ℕ → ℝ) : elementary p 0 = 1 := by rw [elementary]

theorem elementary_succ (p : ℕ → ℝ) (k : ℕ) :
    (k + 1) * elementary p (k + 1) = ∑ i ∈ range (k + 1), (-1) ^ i * p (i + 1) * elementary p (k - i) := by
  rw [elementary, mul_div_cancel₀ _ (by positivity)]

@[simp] theorem elementary_one (p : ℕ → ℝ) : elementary p 1 = p 1 := by simpa using elementary_succ p 0

theorem elementary_two (p : ℕ → ℝ) : elementary p 2 = (p 1 ^ 2 - p 2) / 2 := by
  have := elementary_succ p 1
  simp [sum_range_succ] at this
  linarith

theorem eq_elementary {e : ℕ → ℝ} (zero : e 0 = 1)
    (succ : ∀ k : ℕ, (k + 1) * e (k + 1) = ∑ i ∈ range (k + 1), (-1) ^ i * p (i + 1) * e (k - i)) (k : ℕ) :
    e k = elementary p k := by
  induction k using Nat.case_strong_induction_on with
  | hz => simpa
  | hi k ih =>
    refine mul_left_cancel₀ (a := (k + 1 : ℝ)) (by positivity) ?_
    simp only [succ, elementary_succ, ih _ (Nat.sub_le _ _)]

theorem elementary_congr (h : ∀ l, p (l + 1) = q (l + 1)) (k : ℕ) : elementary p k = elementary q k :=
  eq_elementary (elementary_zero p) (fun k => by simp only [elementary_succ, h]) k

theorem tendsto_elementary {ι : Type*} {f : Filter ι} {P : ι → ℕ → ℝ}
    (h : ∀ l, Tendsto (P · (l + 1)) f (𝓝 (p (l + 1)))) (k : ℕ) :
    Tendsto (fun i => elementary (P i) k) f (𝓝 (elementary p k)) := by
  induction k using Nat.case_strong_induction_on with
  | hz => simpa using tendsto_const_nhds
  | hi k ih =>
    simp only [elementary]
    exact (tendsto_finsetSum _ fun i _ => ((h i).const_mul _).mul (ih _ (Nat.sub_le _ _))).div_const _

theorem elementary_const_succ (M : ℝ) (k : ℕ) :
    (k + 1) * elementary (fun _ => M) (k + 1) = (M - k) * elementary (fun _ => M) k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [elementary_succ, sum_range_succ', sub_mul, Nat.cast_succ, elementary_succ]
    simp [pow_succ, sub_eq_neg_add]

theorem exists_nat_of_elementary_nonneg {M : ℝ} (h : ∀ k, 0 ≤ elementary (fun _ => M) k) : ∃ n : ℕ, M = n := by
  by_contra! ne
  have pos (k : ℕ) : 0 < elementary (fun _ => M) k := by
    induction k with
    | zero => simp
    | succ k ih =>
      exact (h _).lt_of_ne' (right_ne_zero_of_mul
        ((elementary_const_succ M k).trans_ne (mul_ne_zero (sub_ne_zero.2 (ne k)) ih.ne')))
  obtain ⟨k, hk⟩ := exists_nat_gt M
  nlinarith [elementary_const_succ M k, pos k, pos (k + 1), k.cast_nonneg (α := ℝ)]

end FontaineMazurTheory.Weil
