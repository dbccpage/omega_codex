import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.LinearCombination

namespace SteinbergForms

open Polynomial Matrix Finset

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

theorem derivative_det (A : Matrix ι ι K[X]) : derivative A.det = (A.adjugate * A.map derivative).trace := by
  have q (j) : (A.adjugate * A.map derivative) j j = (A.updateCol j fun i => derivative (A i j)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl
  simp only [trace, diag_apply, q, det_apply, map_sum, Units.smul_def, map_zsmul, derivative_prod_finset, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun σ _ => congrArg _ ?_
  rw [← prod_erase_mul _ _ (mem_univ j), updateCol_self]
  exact congrArg (· * _) (prod_congr rfl fun i h => (updateCol_ne (ne_of_mem_erase h)).symm)

theorem charpolyRev_newton (A : Matrix ι ι K) (k : ℕ) :
    A.charpolyRev.coeff (k + 1) * (k + 1) = -∑ i ∈ range (k + 1), A.charpolyRev.coeff (k - i) * (A ^ (1 + i)).trace := by
  let a := A.map (C (R := K))
  obtain ⟨T, t⟩ : ∃ T : ℕ → K[X], ∀ j, T j = ((1 - (X : K[X]) • a).adjugate * a ^ j).trace := ⟨_, fun _ => rfl⟩
  have e (j) : T j = A.charpolyRev * C (A ^ j).trace + X * T (j + 1) := by
    have := congrArg (fun b => (b * a ^ j).trace) (adjugate_mul (1 - (X : K[X]) • a))
    simp only [mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, mul_assoc, ← pow_succ', ← t, smul_eq_mul] at this
    rw [AddMonoidHom.map_trace (C (R := K)), Matrix.map_pow, charpolyRev]; linear_combination this
  have c (j) : (T j).coeff k = ∑ i ∈ range (k + 1), A.charpolyRev.coeff (k - i) * (A ^ (j + i)).trace := by
    induction k generalizing j with
    | zero => rw [e]; simp
    | succ k h => rw [e, coeff_add, coeff_X_mul, h, sum_range_succ' _ (k + 1), add_comm]; simp [add_assoc, add_comm 1]
  have d : (1 - (X : K[X]) • a).map derivative = -a := by ext i j : 1; simp [a, one_apply, apply_ite derivative]
  rw [← coeff_derivative, ← c, t, charpolyRev, derivative_det, d]; simp [a]

end SteinbergForms
