import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RamanujanBound.Chern
open Finset Polynomial Nat
open scoped PowerSeries
variable {R B ι : Type*} [CommRing R] [CommRing B]

def ofRoots [Fintype ι] (x : ι → R) : R⟦X⟧ := ∏ i, (1 + PowerSeries.C (x i) * .X)

section
variable [Fintype ι] (x : ι → R)

theorem coeff_ofRoots (n : ℕ) : (ofRoots x).coeff n = ∑ t : Finset ι, if n = #t then ∏ i ∈ t, x i else 0 := by
  simp only [ofRoots, prod_one_add, prod_mul_distrib, ← map_prod, prod_const, map_sum, PowerSeries.coeff_C_mul_X_pow, powerset_univ]

theorem coeff_ofRoots_eq_zero {n : ℕ} (h : Fintype.card ι < n) : (ofRoots x).coeff n = 0 :=
  (coeff_ofRoots x n).trans (sum_eq_zero fun t _ => by simp [(t.card_le_univ.trans_lt h).ne'])

theorem sum_coeff_ofRoots (y : R) : ∑ n ∈ range (Fintype.card ι + 1), (ofRoots x).coeff n * y ^ (Fintype.card ι - n) = ∏ i, (x i + y) := by
  classical
  simp only [coeff_ofRoots, sum_mul]
  rw [sum_comm, prod_add]
  simp [card_le_univ, card_sdiff]

theorem coeff_ofRoots_top : (ofRoots x).coeff (Fintype.card ι) = ∏ i, x i := by
  classical
  simp [coeff_ofRoots, eq_comm (a := Fintype.card ι), card_eq_iff_eq_univ]

theorem rescale_ofRoots (r : R) : (ofRoots x).rescale r = ofRoots fun i => r * x i := by
  ext n
  simp only [PowerSeries.coeff_rescale, coeff_ofRoots, mul_sum]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp [prod_mul_distrib, *]
end

variable [Algebra ℂ R] [Algebra ℂ B]

theorem eq_of_eval {P Q : R[X]} {s : ℕ → ℕ} (i : s.Injective) (h : ∀ n, P.eval (s n : R) = Q.eval (s n : R)) : P = Q := by
  rw [← sub_eq_zero]
  replace h (n) : (P - Q).eval (s n : R) = 0 := by simp [h]
  generalize P - Q = P at h
  ext j
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  have : ∑ j ∈ P.support, monomial j (φ (P.coeff j)) = 0 := by
    refine eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem (Nat.cast_injective.comp i) fun n => ?_)
    have e (a : R) (m j : ℕ) : φ (a * m ^ j) = φ a * m ^ j := by simp only [← Nat.cast_pow, ← nsmul_eq_mul', map_nsmul]
    simpa [eval_finsetSum, P.eval_eq_sum, sum_def, e] using congrArg φ (h n)
  by_cases z : P.coeff j = 0
  · simp [z]
  · simpa [coeff_monomial, z] using congrArg (coeff · j) this

theorem isUnit_succ (n : ℕ) : IsUnit (n + 1 : R) := by simpa using (Nat.cast_add_one_ne_zero (R := ℂ) n).isUnit.map (algebraMap ℂ R)

structure Solves (N c : R⟦X⟧) : Prop where
  const : c.constantCoeff = 1
  deriv : PowerSeries.derivative c = c * N

theorem Solves.unique {N c c' : R⟦X⟧} (h : Solves N c) (h' : Solves N c') : c = c' := by
  ext n
  induction n using Nat.case_strong_induction_on with
  | hz => simp [h.const, h'.const]
  | hi n ih =>
    rw [← (isUnit_succ n).mul_left_inj, ← PowerSeries.coeff_derivative, ← PowerSeries.coeff_derivative, h.deriv, h'.deriv,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    exact sum_congr rfl fun a m => by rw [ih a.1 (by simp at m; omega)]

def solution (N : R⟦X⟧) : ℕ → R
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), solution N i * N.coeff (n - i)) * Ring.inverse (n + 1 : R)

theorem solves (N : R⟦X⟧) : Solves N (.mk (solution N)) := by
  refine ⟨by simp [solution], PowerSeries.ext fun n => ?_⟩
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, solution, Ring.inverse_mul_cancel_right _ _ (isUnit_succ n), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  simp

def sums (Q : R[X]) : R⟦X⟧ := .mk fun j => (-1) ^ j * ((j + 1)! * Q.coeff (j + 1))

def newton (Q : R[X]) : R⟦X⟧ := .mk (solution (sums Q))

theorem solves_newton (Q : R[X]) : Solves (sums Q) (newton Q) := solves _

theorem newton_add (P Q : R[X]) : newton (P + Q) = newton P * newton Q := by
  have : sums (P + Q) = sums P + sums Q := by ext; simp [sums, mul_add]
  refine (solves_newton _).unique ⟨by simp [(solves_newton _).const], ?_⟩
  simp only [Derivation.leibniz, (solves_newton _).deriv, this, smul_eq_mul]; ring

theorem newton_C (r : R) : newton (C r) = 1 := (solves_newton _).unique ⟨by simp, by ext; simp [sums]⟩

theorem newton_sum (s : Finset ι) (P : ι → R[X]) : newton (∑ i ∈ s, P i) = ∏ i ∈ s, newton (P i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using newton_C (0 : R)
  | cons _ _ _ ih => simp [newton_add, ih]

theorem newton_map (φ : R →+* B) (Q : R[X]) : newton (Q.map φ) = (newton Q).map φ := by
  have : sums (Q.map φ) = (sums Q).map φ := by ext; simp [sums]
  refine (solves_newton _).unique ⟨(congrArg φ (solves_newton Q).const).trans φ.map_one, ?_⟩
  rw [this, ← map_mul, ← (solves_newton Q).deriv]
  ext; simp [PowerSeries.coeff_derivative]

def Powers (u : R) (P : R[X]) : Prop := ∀ n : ℕ, P.eval (n : R) = u ^ n

namespace Powers
variable {u : R} {P : R[X]} (h : Powers u P)
include h

omit [Algebra ℂ R] in
theorem coeff_zero : P.coeff 0 = 1 := by simpa [coeff_zero_eq_eval_zero] using h 0

theorem derivative : P.derivative = C (P.coeff 1) * P := eq_of_eval Function.injective_id fun m => by
  have : P.comp (X + C (m : R)) = P * C (u ^ m) := eq_of_eval Function.injective_id fun n => by simpa [h n, pow_add] using h (n + m)
  simpa [h m, derivative_comp, ← coeff_zero_eq_eval_zero P.derivative, coeff_derivative, -map_pow] using congr(($this).derivative.eval 0)

theorem coeff (j : ℕ) : j ! * P.coeff j = P.coeff 1 ^ j := by
  induction j with
  | zero => simp [h.coeff_zero]
  | succ j ih =>
    have := congr(($(h.derivative)).coeff j)
    rw [coeff_derivative, coeff_C_mul] at this
    push_cast [factorial_succ]
    linear_combination j ! * this + P.coeff 1 * ih

theorem newton : newton P = 1 + PowerSeries.C (P.coeff 1) * .X := by
  refine (solves_newton _).unique ⟨by simp, ?_⟩
  simp only [sums, h.coeff]
  ext (_ | n) <;> simp [add_mul, mul_assoc, PowerSeries.coeff_succ_X_mul, pow_succ, mul_comm (P.coeff 1)]

end Powers

omit [Algebra ℂ R] in
theorem prod_one_sub [Fintype ι] {u : ι → R} {P : ι → R[X]} (h : ∀ i, Powers (u i) (P i)) (d : (∏ i, (1 - P i)).natDegree ≤ Fintype.card ι) :
    ∏ i, (1 - u i) = (-1) ^ Fintype.card ι * ∏ i, (P i).coeff 1 := by
  have e (i) : 1 - P i = X * -(P i).divX := by
    have := X_mul_divX_add (P i)
    rw [(h i).coeff_zero, map_one] at this
    linear_combination this
  have v (i) : (P i).eval 1 = u i := by simpa using h i 1
  have := eval_eq_sum_range' (Nat.lt_succ_of_le d) 1
  simp only [eval_prod, eval_sub, eval_one, v] at this
  simp only [this, e, prod_mul_distrib, prod_const, Finset.card_univ, coeff_X_pow_mul', sum_range_succ]
  rw [sum_eq_zero fun i m => by simp [(mem_range.1 m).not_ge]]
  simp only [le_refl, ite_true, Nat.sub_self, coeff_zero_prod, coeff_neg, coeff_divX]
  simp [prod_neg]

end RamanujanBound.Chern
