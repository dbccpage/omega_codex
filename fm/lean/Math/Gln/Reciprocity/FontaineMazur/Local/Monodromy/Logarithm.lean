import Mathlib

open Polynomial
open IsNilpotent (exp exp_eq_sum exp_add_of_commute)

namespace FontaineMazurTheory.Local.Monodromy

theorem exists_leftInverse (B : ℚ[X]) : ∀ n, ∃ L : ℚ[X], X ^ n ∣ L.comp (X + X ^ 2 * B) - X
  | 0 => by simp
  | n + 1 => by
    obtain ⟨L, D, h⟩ := exists_leftInverse B n
    obtain ⟨E, hE⟩ : X ∣ D - (1 + X * B) ^ n * D.comp (X + X ^ 2 * B) := by
      simp [X_dvd_iff, coeff_zero_eq_eval_zero]
    have : (X + X ^ 2 * B) ^ n = X ^ n * (1 + X * B) ^ n := by rw [← mul_pow]; ring
    refine ⟨L - X ^ n * D, E, ?_⟩
    rw [sub_comp, mul_comp, X_pow_comp, this]
    linear_combination h + X ^ n * hE

theorem exists_rightInverse (B : ℚ[X]) : ∀ n, ∃ L : ℚ[X], X ^ n ∣ L + X * (L ^ 2 * B.comp (X * L)) - 1
  | 0 => by simp
  | n + 1 => by
    obtain ⟨L, h⟩ := exists_rightInverse B n
    set L' := 1 - X * (L ^ 2 * B.comp (X * L)) with hL
    have near : X ^ n ∣ L' - L := by convert h.neg_right using 1; rw [hL]; ring
    obtain ⟨E, hE⟩ := near.trans (sub_dvd_eval_sub L' L (X ^ 2 * (B.map C).comp (C X * X)))
    simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_C, eval_map] at hE
    change L' ^ 2 * B.comp (X * L') - L ^ 2 * B.comp (X * L) = _ at hE
    exact ⟨L', E, by linear_combination hL + X * hE⟩

variable {A : Type} [Ring A] [Algebra ℚ A] {N N' u : A}

variable (A) in
theorem exists_expPolynomial (r : ℕ) : ∃ B : ℚ[X], ∀ N : A, N ^ r = 0 → exp N - 1 = aeval N (X + X ^ 2 * B) := by
  refine ⟨∑ i ∈ Finset.range r, ((i + 1 + 1).factorial : ℚ)⁻¹ • X ^ i, fun N h => ?_⟩
  rw [exp_eq_sum (k := r + 1 + 1) (pow_eq_zero_of_le (by omega) h), Finset.sum_range_succ', Finset.sum_range_succ']
  simp [Finset.mul_sum, ← pow_add, add_comm 2, add_comm N]

theorem exists_exp_eq (h : IsNilpotent (u - 1)) : ∃ N, IsNilpotent N ∧ exp N = u := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨B, hB⟩ := exists_expPolynomial A r
  obtain ⟨L, D, hD⟩ := exists_rightInverse B r
  have zero : aeval (u - 1) (X * L) ^ r = 0 := by rw [← map_pow, mul_pow]; simp [hr]
  have eq : (X + X ^ 2 * B).comp (X * L) = X + X ^ r * (X * D) := by
    simp only [add_comp, mul_comp, pow_comp, X_comp]; linear_combination X * hD
  refine ⟨_, ⟨r, zero⟩, (sub_left_inj (a := 1)).1 ?_⟩
  rw [hB _ zero, ← aeval_comp, eq]
  simp [hr]

theorem exp_nsmul (h : IsNilpotent N) : ∀ m : ℕ, exp (m • N) = exp N ^ m
  | 0 => by simp
  | m + 1 => by
    rw [succ_nsmul, exp_add_of_commute ((Commute.refl N).smul_left m) (h.smul m) h, exp_nsmul h m, pow_succ]

theorem semiconjBy_exp (h : IsNilpotent N) (h' : IsNilpotent N') (eq : SemiconjBy u N N') :
    SemiconjBy u (exp N) (exp N') := by
  obtain ⟨r, h⟩ := h
  obtain ⟨s, h'⟩ := h'
  rw [exp_eq_sum (pow_eq_zero_of_le (le_max_left r s) h), exp_eq_sum (pow_eq_zero_of_le (le_max_right r s) h')]
  simp [SemiconjBy, Finset.mul_sum, Finset.sum_mul, (eq.pow_right _).eq]

variable {k n : Type} [Field k] [CharZero k] [Fintype n] [DecidableEq n]

open Matrix in
theorem exp_transpose {N : Matrix n n k} (h : IsNilpotent N) : exp Nᵀ = (exp N)ᵀ := by
  obtain ⟨r, h⟩ := h
  rw [exp_eq_sum h, exp_eq_sum (k := r) (by rw [← transpose_pow, h, transpose_zero])]
  simp [transpose_sum]

open Matrix in
theorem exp_mulVec {N : Matrix n n k} (h : IsNilpotent N) {v : n → k} (hv : N *ᵥ v = 0) : exp N *ᵥ v = v := by
  obtain ⟨r, h⟩ := h
  rw [exp_eq_sum (pow_eq_zero_of_le r.le_succ h), Finset.sum_range_succ']
  simp [add_mulVec, sum_mulVec, smul_mulVec, pow_succ, ← mulVec_mulVec, hv]

variable (k n) in
theorem exists_log [TopologicalSpace k] [IsTopologicalRing k] :
    ∃ log : Matrix n n k → Matrix n n k, Continuous log ∧ ∀ N, IsNilpotent N → log (exp N) = N := by
  obtain ⟨B, hB⟩ := exists_expPolynomial (Matrix n n k) (Fintype.card n)
  obtain ⟨L, D, hD⟩ := exists_leftInverse B (Fintype.card n)
  refine ⟨fun u => aeval (u - 1) L, L.continuous_aeval.comp (by fun_prop), fun N h => ?_⟩
  have zero : N ^ Fintype.card n = 0 := by
    simpa [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero] using N.aeval_self_charpoly
  simp only [hB N zero, ← aeval_comp, sub_eq_iff_eq_add.1 hD]
  simp [zero]

end FontaineMazurTheory.Local.Monodromy
