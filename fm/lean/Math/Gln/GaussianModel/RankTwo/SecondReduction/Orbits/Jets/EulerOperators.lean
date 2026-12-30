import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RankTwoForms.Integers.Orbits
open Polynomial

variable {F : Type} [Field F] {P g p : F[X]} {e r : ℕ}

def euler : F[X] →ₐ[F] Module.End F F[X] := aeval (LinearMap.mulLeft F X ∘ₗ derivative)

theorem coeff_euler (P p : F[X]) (k : ℕ) : (euler P p).coeff k = P.eval (k : F) * p.coeff k := by
  induction P using Polynomial.induction_on generalizing p with
  | C a => simp [euler]
  | add P Q h k => simp [h, k, add_mul]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, h]
    cases k <;> simp [euler, coeff_derivative]; ring

theorem natDegree_euler_le : (euler P p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ l => by rw [coeff_euler, coeff_eq_zero_of_natDegree_lt l, mul_zero]

theorem euler_X_pow (k : ℕ) : euler P (X ^ k) = C (P.eval (k : F)) * X ^ k := by ext; simp +contextual [coeff_euler]

theorem euler_shift (a : ℕ) : euler (P.comp (X - C (a : F))) (X ^ a * p) = X ^ a * euler P p := by ext; simp +contextual [coeff_euler, coeff_X_pow_mul']

theorem dvd_euler (l : P.natDegree ≤ r) (h : g ^ (e + r) ∣ p) : g ^ e ∣ euler P p := by
  have k n : g ^ (e + r - n) ∣ ((LinearMap.mulLeft F X ∘ₗ derivative : Module.End F F[X]) ^ n) p := by
    induction n with
    | zero => exact h
    | succ n h => rw [pow_succ']; exact (pow_sub_one_dvd_derivative_of_pow_dvd h).mul_left X
  rw [euler, aeval_eq_sum_range, LinearMap.sum_apply]
  exact Finset.dvd_sum fun n m => by rw [LinearMap.smul_apply, smul_eq_C_mul]; exact ((pow_dvd_pow _ (by grind)).trans (k n)).mul_left _

def binomial (n r : ℕ) : F[X] := C (r.factorial : F)⁻¹ * (descPochhammer F r).comp (C (n : F) - X)

theorem natDegree_binomial_le (n r : ℕ) : (binomial n r : F[X]).natDegree ≤ r :=
  (natDegree_C_mul_le ..).trans (natDegree_comp_le.trans (by rw [descPochhammer_natDegree, ← neg_sub, natDegree_neg, natDegree_X_sub_C, mul_one]))

theorem eval_binomial [CharZero F] (n r k a : ℕ) : (binomial n r).eval (k - a : F) =
    if k ≤ n + a then ((n + a - k).choose r : F) else (-1) ^ r * ((k - (n + a) + r - 1).choose r : F) := by
  rw [binomial, eval_mul, eval_comp, eval_sub, eval_C, eval_C, eval_X, inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 r.factorial_ne_zero)]
  split_ifs with l
  · rw [show (n - (k - a) : F) = (n + a - k : ℕ) by push_cast [l]; ring, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  · have := ascPochhammer_eval_neg_eq_descPochhammer F (n - (k - a)) r
    rw [show (-(n - (k - a)) : F) = (k - (n + a) : ℕ) by push_cast [le_of_not_ge l]; ring, ascPochhammer_nat_eq_natCast_ascFactorial,
      Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul] at this
    rw [mul_left_comm, this, ← mul_assoc, ← mul_pow]; simp

end RankTwoForms.Integers.Orbits
