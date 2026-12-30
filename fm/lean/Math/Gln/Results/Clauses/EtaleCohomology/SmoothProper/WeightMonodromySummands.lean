import Gln.Results.Clauses.EtaleCohomology.SmoothProper.PuritySteps
import Gln.Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Logarithm

set_option autoImplicit false

open Polynomial
open IsNilpotent (exp exp_eq_sum)

namespace MainClauses.ArithmeticGeometry.Proper

theorem commute_of_commute_exp {A : Type} [Ring A] [Algebra ℚ A] {P N : A} (nil : IsNilpotent N) (h : Commute P (exp N)) : Commute P N := by
  obtain ⟨r, hr⟩ := nil
  obtain ⟨B, hB⟩ := FontaineMazurTheory.Local.Monodromy.exists_expPolynomial A r
  obtain ⟨L, D, hD⟩ := FontaineMazurTheory.Local.Monodromy.exists_leftInverse B r
  have log : aeval (exp N - 1) L = N := by
    rw [hB N hr, ← aeval_comp, eq_add_of_sub_eq hD]
    simp [hr]
  rw [← log, aeval_eq_sum_range]
  exact .sum_right _ _ _ fun i _ => ((h.sub_right (.one_right P)).pow_right i).smul_right _

theorem exp_mul {k n m : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {N : Matrix n n k} {M : Matrix m m k}
    {S : Matrix n m k} (nil : IsNilpotent N) (nil' : IsNilpotent M) (h : N * S = S * M) : exp N * S = S * exp M := by
  obtain ⟨a, ha⟩ := nil
  obtain ⟨b, hb⟩ := nil'
  rw [exp_eq_sum (pow_eq_zero_of_le (le_max_left a b) ha), exp_eq_sum (pow_eq_zero_of_le (le_max_right a b) hb), Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.mul_smul, ReciprocityAllWeights.WeightMonodromy₂.pow_comm h]

theorem away : St_Away := by
  intro p ℓ r r' w _ _ F ρ ρ' ⟨S, T, one, h⟩ pure Φ j pos hΦ
  obtain ⟨N, nil, ⟨τ, hτ, e⟩, near, rel, P⟩ := pure Φ j pos hΦ
  have comm : S * T * N = N * (S * T) := commute_of_commute_exp nil (show S * T * exp N = exp N * (S * T) by
    rw [← e, Matrix.mul_assoc, (h τ).2, ← Matrix.mul_assoc, ← (h τ).1, Matrix.mul_assoc])
  obtain ⟨M, c, d⟩ : ∃ M, N * S = S * M ∧ M * T = T * N := ⟨T * N * S,
    by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, comm, Matrix.mul_assoc, Matrix.mul_assoc, one, Matrix.mul_one],
    by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, one, Matrix.one_mul]⟩
  have cancel {A B : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} (eq : S * A = S * B) : A = B := by
    simpa only [← Matrix.mul_assoc, one, Matrix.one_mul] using congrArg (T * ·) eq
  have nil' : IsNilpotent M := nil.imp fun i hi => cancel (by rw [← ReciprocityAllWeights.WeightMonodromy₂.pow_comm c, hi, Matrix.zero_mul, Matrix.mul_zero])
  refine ⟨M, nil', ⟨τ, hτ, cancel (by rw [← (h τ).1, e, exp_mul nil nil' c])⟩, near.mono fun g hg deg => (hg deg).imp fun a ha => cancel ?_,
    cancel ?_, P.of_retract one (h Φ).1 (h Φ).2.symm c d⟩
  · rw [← (h g).1, ha, exp_mul (nil.smul a) (nil'.smul a) (by rw [Matrix.smul_mul, c, Matrix.mul_smul])]
  · rw [← Matrix.mul_assoc, ← c, Matrix.mul_assoc, ← (h Φ).1, ← Matrix.mul_assoc, rel, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, c,
      ← Matrix.mul_assoc, (h Φ).1, Matrix.mul_assoc]

end MainClauses.ArithmeticGeometry.Proper
