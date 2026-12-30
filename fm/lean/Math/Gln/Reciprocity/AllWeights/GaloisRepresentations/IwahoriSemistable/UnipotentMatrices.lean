import Mathlib

open Matrix Polynomial

namespace ReciprocityAllWeights.LocalGlobalCompatibility.Away

variable {E n : Type} [Field E] [CharZero E] [Fintype n] [DecidableEq n] {A B N : Matrix n n E}

theorem eq_one_of_pow {m : ℕ} (pos : 0 < m) (h : A ^ m = 1) (u : IsNilpotent (A - 1)) : A = 1 := by
  obtain ⟨k, hk⟩ := u
  have free : Squarefree (minpoly E A) :=
    (separable_X_pow_sub_C (1 : E) (Nat.cast_ne_zero.2 pos.ne') one_ne_zero).squarefree.squarefree_of_dvd (minpoly.dvd E A (by simp [h]))
  obtain ⟨p, hp⟩ := (free.dvd_pow_iff_dvd k.succ_ne_zero).1 (minpoly.dvd E A (p := (X - 1) ^ (k + 1)) (by simp [pow_succ, hk]))
  simpa [sub_eq_zero] using congrArg (aeval A) hp

omit [CharZero E] in
theorem unipotent_mul (c : Commute A B) (a : IsNilpotent (A - 1)) (b : IsNilpotent (B - 1)) : IsNilpotent (A * B - 1) := by
  have k : Commute (A - 1) B := c.sub_left (.one_left B)
  rw [show A * B - 1 = (A - 1) * B + (B - 1) by noncomm_ring]
  obtain ⟨m, hm⟩ := a
  exact Commute.isNilpotent_add ((k.mul_left (.refl B)).sub_right (.one_right _)) ⟨m, by rw [k.mul_pow, hm, zero_mul]⟩ b

theorem commute_exp (c : Commute A N) : Commute A (IsNilpotent.exp N) :=
  Commute.sum_right _ _ _ fun i _ => (c.pow_right i).smul_right _

theorem unipotent_of_mul_exp (c : Commute A N) (nil : IsNilpotent N) (h : IsNilpotent (A * IsNilpotent.exp N - 1)) : IsNilpotent (A - 1) := by
  have := unipotent_mul (commute_exp (c.mul_left (commute_exp (.refl N)).symm).neg_right) h nil.neg.isNilpotent_exp_sub_one
  rwa [mul_assoc, nil.exp_mul_exp_neg_self, mul_one] at this

omit [CharZero E] in
theorem trace_mul_eq_zero {ν : E} (h : B * N = ν • (N * B)) (nil : IsNilpotent N) : (B * N).trace = 0 := by
  have key (m : ℕ) : ∃ (X : Matrix n n E) (μ : E), (N * B) ^ m = N ^ m * X ∧ X * N = μ • (N * X) := by
    induction m with
    | zero => exact ⟨1, 1, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨X, μ, a, b⟩ := ih
      refine ⟨μ • (X * B), ν * μ, ?_, ?_⟩
      · rw [pow_succ, a, mul_assoc, ← mul_assoc X, b, pow_succ]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      · rw [smul_mul_assoc, mul_assoc, h, mul_smul_comm, ← mul_assoc, b]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]
        rw [mul_left_comm]
  obtain ⟨m, hm⟩ := nil
  obtain ⟨X, -, a, -⟩ := key m
  rw [trace_mul_comm]
  exact (isNilpotent_trace_of_isNilpotent ⟨m, by rw [a, hm, zero_mul]⟩).eq_zero

theorem trace_mul_exp {ν : E} (h : A * N = ν • (N * A)) (nil : IsNilpotent N) : (A * IsNilpotent.exp N).trace = A.trace := by
  obtain ⟨k, hk⟩ := id nil
  rw [IsNilpotent.exp_eq_sum (k := k + 1) (by rw [pow_succ, hk, zero_mul]), Finset.mul_sum, trace_sum, Finset.sum_range_succ',
    Finset.sum_eq_zero fun i _ => ?_]
  · simp
  · rw [mul_smul_comm, trace_smul, pow_succ, ← mul_assoc, trace_mul_eq_zero (ν := ν) ?_ nil, smul_zero]
    rw [mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, h, smul_mul_assoc, mul_assoc]

omit [CharZero E] in
theorem unipotent_conj (u : GL n E) (h : IsNilpotent (A - 1)) : IsNilpotent (u.val * A * (u⁻¹).val - 1) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [show u.val * A * (u⁻¹).val - 1 = u.val * (A - 1) * (u⁻¹).val by rw [mul_sub, sub_mul, mul_one, Units.mul_inv], Units.conj_pow, hm,
    mul_zero, zero_mul]

end ReciprocityAllWeights.LocalGlobalCompatibility.Away
