import Gln.Reciprocity.FontaineMazur.Heights.FourPoints.JetLatticeShortVectors

open Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Heights

variable {K : ℕ}

theorem sum_range_ite_le {M : Type} [AddCommMonoid M] (k : Fin (K + 1)) (x y : M) :
    ∑ l ∈ range K, (if k.1 ≤ l then x else y) = (K - k.1) • x + k.1 • y := by
  rw [← sum_range_add_sum_Ico _ k.is_le, sum_ite_of_false (by simp), sum_ite_of_true (by simp +contextual),
    sum_const, sum_const, card_range, Nat.card_Ico, add_comm]

theorem sum_weight_mul_jetSize (m K : ℕ) (ε A W : ℝ) :
    ∑ v, ∑ k : Fin (K + 1), (K + ε * (K - 2 * k.1)) / 2 * (A + jetSize m K v k * W) =
      K * (2 * (K + 1) * A + (2 * ∑ k, (sides m K k : ℝ) + ε * ((K + 1) * (K + 2) / 6)) * W) := by
  have odd (f : Fin (K + 1) → ℝ) (h : ∀ k, f k.rev = f k) : ∑ k, (K - 2 * k.1) * f k = 0 := by
    refine CharZero.eq_neg_self_iff.1 ?_
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    rw [Fin.revPerm_apply, h, Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub k.is_le]
    ring
  have sq (n : ℕ) : ∑ k ∈ range n, (K - 2 * k : ℝ) ^ 2 = n * (K + 1 - n) ^ 2 + n * (n ^ 2 - 1) / 3 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [sum_comm]
  trans ∑ k : Fin (K + 1), ((K - 2 * k.1) * (2 * ε * (A + sides m K k * W) + K * W / 2) +
    ε * W / 2 * (K - 2 * k.1 : ℝ) ^ 2 + 2 * K * W * sides m K k + 2 * K * A)
  · refine sum_congr rfl fun k _ => ?_
    simp only [Fin.sum_univ_four, jetSize, Matrix.cons_val]
    ring
  simp only [sum_add_distrib]
  rw [odd _ fun k => by simp [sides, side, Nat.choose_symm k.is_le], ← mul_sum, ← mul_sum,
    ← sum_range fun k => (K - 2 * k : ℝ) ^ 2, sq, sum_const, card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem mean_first_jets (hK : 0 < K) (m : ℕ) (C A W : ℝ) :
    (∑ v, ∑ l ∈ range K, (C + ∑ k : Fin (K + 1) with k.1 ≤ l, (A + jetSize m K v k * W))) / K =
      4 * C + (2 * (K + 1) * A + (2 * ∑ k, (sides m K k : ℝ) + (K + 1) * (K + 2) / 6) * W) := by
  have e (v) : ∑ l ∈ range K, (C + ∑ k : Fin (K + 1) with k.1 ≤ l, (A + jetSize m K v k * W)) =
      K * C + ∑ k : Fin (K + 1), (K + 1 * (K - 2 * k.1)) / 2 * (A + jetSize m K v k * W) := by
    simp only [sum_filter]
    rw [sum_add_distrib, sum_comm, sum_const, card_range, nsmul_eq_mul]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [sum_range_ite_le, smul_zero, nsmul_eq_mul, Nat.cast_sub k.is_le]
    ring
  simp only [e]
  rw [sum_add_distrib, sum_weight_mul_jetSize, Fin.sum_univ_four, div_eq_iff (by positivity)]
  ring

theorem mean_last_jets (hK : 0 < K) (m : ℕ) (C A W : ℝ) :
    (∑ v, ∑ l ∈ range K, (C + ∑ k : Fin (K + 1) with ¬k.1 ≤ l, (A + jetSize m K v k * W))) / K =
      4 * C + (2 * (K + 1) * A + (2 * ∑ k, (sides m K k : ℝ) - (K + 1) * (K + 2) / 6) * W) := by
  have e (v) : ∑ l ∈ range K, (C + ∑ k : Fin (K + 1) with ¬k.1 ≤ l, (A + jetSize m K v k * W)) =
      K * C + ∑ k : Fin (K + 1), (K + -1 * (K - 2 * k.1)) / 2 * (A + jetSize m K v k * W) := by
    simp only [sum_filter, ite_not]
    rw [sum_add_distrib, sum_comm, sum_const, card_range, nsmul_eq_mul]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [sum_range_ite_le, smul_zero, nsmul_eq_mul]
    ring
  simp only [e]
  rw [sum_add_distrib, sum_weight_mul_jetSize, Fin.sum_univ_four, div_eq_iff (by positivity)]
  ring

end FontaineMazurTheory.Heights
