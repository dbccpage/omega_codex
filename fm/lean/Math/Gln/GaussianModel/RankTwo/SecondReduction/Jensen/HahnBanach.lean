import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Field

namespace RankTwoForms.Integers.Jensen
open Finset

theorem exists_of_dual {P α : Type} [Fintype P] [DecidableEq α] (row : P → α) (W : P → ℝ) {D D' : ℝ} (pos : 0 ≤ D) (lt : D < D')
    (h : ∀ (ν : P → ℝ) (b : ℝ), b ∈ Set.Icc 0 1 → (∀ z, ν z + b ∈ Set.Icc 0 1) → (∀ x, ∑ z with row z = x, ν z = 0) → ∑ z, ν z * W z ≤ D) :
    ∃ u : α → ℝ, ∑ z, max 0 (W z - u (row z)) < D' ∧ ∑ z, max 0 (u (row z) - W z) < D' := by
  classical
  by_contra no
  have convex {f g k : P → ℝ} {a b : ℝ} (h : ∑ z, max 0 (f z) < D') (h' : ∑ z, max 0 (g z) < D') (p : 0 ≤ a) (q : 0 ≤ b) (e : a + b = 1)
      (eq : ∀ z, k z = a * f z + b * g z) : ∑ z, max 0 (k z) < D' := by
    refine lt_of_le_of_lt ?_ (convex_Iio D' h h' p q e)
    simp only [smul_eq_mul, mul_sum, ← sum_add_distrib, eq]
    exact sum_le_sum fun z _ => max_le (by positivity) (by gcongr <;> simp)
  obtain ⟨f, sep⟩ := geometric_hahn_banach_open_point (x := W)
    (s := {W | ∃ u : α → ℝ, ∑ z, max 0 (W z - u (row z)) < D' ∧ ∑ z, max 0 (u (row z) - W z) < D'})
    (fun _ ⟨u, h, k⟩ _ ⟨u', h', k'⟩ a b p q e => ⟨a • u + b • u', convex h h' p q e fun _ => by simp; ring, convex k k' p q e fun _ => by simp; ring⟩)
    (by rw [Set.ofPred_exists]; exact isOpen_iUnion fun _ => (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)) no
  obtain ⟨ν, eq⟩ : ∃ ν : P → ℝ, ∀ W, f W = ∑ z, ν z * W z := ⟨_, fun W => (f.1.pi_apply_eq_sum_univ W).trans (sum_congr rfl fun _ _ => mul_comm ..)⟩
  have zero (u : α → ℝ) : ∑ z, ν z * u (row z) = 0 := by
    rw [← eq]; by_contra n
    simpa [n] using sep ((f W / f fun z => u (row z)) • fun z => u (row z)) ⟨(f W / f fun z => u (row z)) • u, by simp; linarith⟩
  obtain ⟨z, -, ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ z, ν z * W z ≠ 0 by simpa [eq] using (sep 0 ⟨0, by simp; linarith⟩).ne')
  obtain ⟨x, -, hi⟩ := exists_max_image univ ν ⟨z, mem_univ _⟩
  obtain ⟨y, -, lo⟩ := exists_min_image univ ν ⟨z, mem_univ _⟩
  have total : ∑ z, ν z = 0 := by simpa using zero 1
  have x0 : 0 < ν x := let ⟨z, m, l⟩ := exists_pos_of_sum_zero_of_exists_nonzero ν total ⟨z, mem_univ _, left_ne_zero_of_mul ne⟩; l.trans_le (hi z m)
  have y0 : ν y ≤ 0 := not_lt.1 fun l => (sum_pos (fun z m => l.trans_le (lo z m)) ⟨z, mem_univ _⟩).ne' total
  have gap : 0 < ν x - ν y := by linarith
  have le (x y : P) : ∑ z, max 0 ((if z = x then D else 0) - if z = y then D else 0) < D' :=
    (sum_le_sum (g := fun z => if z = x then D else 0) fun z _ => by split_ifs <;> simp [pos]).trans_lt (by simpa)
  have a := sep (fun z => (if z = x then D else 0) - if z = y then D else 0) ⟨0, by simpa using le x y, by simpa using le y x⟩
  have b := h (ν · / (ν x - ν y)) (-ν y / (ν x - ν y)) (by simp [le_div_iff₀ gap, div_le_iff₀ gap, y0, x0.le])
    (fun z => by simp [← add_div, le_div_iff₀ gap, div_le_iff₀ gap, lo, hi]) fun c => by simpa [← sum_div, gap.ne', sum_filter] using zero fun x => if x = c then 1 else 0
  simp only [div_mul_eq_mul_div, ← sum_div, div_le_iff₀ gap] at b
  simp [eq, mul_sub] at a; linarith

end RankTwoForms.Integers.Jensen
