import Gln.ForMathlib.Polynomial.ProjectiveLine.JetMatrix

open Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Heights

open ParabolicBundle Polynomial

variable {K : ℕ}

def rootedSubst (K : ℕ) (γ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ :=
  substMatrix γ (K + 1) (K + 1) * Matrix.diagonal fun k => √(K.choose k.1)

theorem sum_pow_mul_substMatrix (γ : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) (k : Fin (K + 1)) :
    ∑ j : Fin (K + 1), x ^ j.1 * substMatrix γ (K + 1) (K + 1) j k =
      (γ 0 1 + γ 0 0 * x) ^ k.1 * (γ 1 1 + γ 1 0 * x) ^ (K - k.1) := by
  have lin (a b : ℝ) (n : ℕ) : ((C a + b • X : ℝ[X]) ^ n).natDegree ≤ n * 1 :=
    natDegree_pow_le_of_le n (by rw [smul_eq_C_mul, add_comm]; exact natDegree_linear_le)
  have h := eval_eq_sum_range' (n := K + 1) ((natDegree_mul_le_of_le (lin (γ 0 1) (γ 0 0) k)
    (lin (γ 1 1) (γ 1 0) (K - k.1))).trans_lt (by omega)) x
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_smul, eval_X, smul_eq_mul] at h
  rw [h, sum_range]
  exact sum_congr rfl fun j _ => by rw [substMatrix_apply, mul_comm]; rfl

theorem rootedSubst_gram {γ δ : Matrix (Fin 2) (Fin 2) ℝ} (h : γᵀ * γ = δᵀ * δ) :
    rootedSubst K γ * (rootedSubst K γ)ᵀ = rootedSubst K δ * (rootedSubst K δ)ᵀ := by
  let V := vandermonde fun i : Fin (K + 1) => (i.1 : ℝ)
  have unit : IsUnit V := (isUnit_iff_isUnit_det V).2
    (det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp Fin.val_injective)).isUnit
  have key (γ : Matrix (Fin 2) (Fin 2) ℝ) (i j) : (V * rootedSubst K γ * (V * rootedSubst K γ)ᵀ) i j =
      ((γᵀ * γ) 1 1 + (γᵀ * γ) 0 1 * (i.1 + j.1) + (γᵀ * γ) 0 0 * (i.1 * j.1)) ^ K := by
    have e (i k) : (V * rootedSubst K γ) i k =
        (γ 0 1 + γ 0 0 * i.1) ^ k.1 * (γ 1 1 + γ 1 0 * i.1) ^ (K - k.1) * √(K.choose k.1) := by
      rw [rootedSubst, ← mul_assoc, mul_diagonal, ← sum_pow_mul_substMatrix]; rfl
    trans ((γ 0 1 + γ 0 0 * i.1) * (γ 0 1 + γ 0 0 * j.1) + (γ 1 1 + γ 1 0 * i.1) * (γ 1 1 + γ 1 0 * j.1)) ^ K
    · rw [add_pow, sum_range, Matrix.mul_apply]
      refine sum_congr rfl fun k _ => ?_
      rw [transpose_apply, e, e, mul_mul_mul_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_pow, mul_pow,
        mul_mul_mul_comm]
    · congr 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply]
      ring
  have : V * rootedSubst K γ * (V * rootedSubst K γ)ᵀ = V * rootedSubst K δ * (V * rootedSubst K δ)ᵀ := by
    ext i j; rw [key, key, h]
  refine ((isUnit_transpose V).2 unit).mul_right_cancel (unit.mul_left_cancel ?_)
  simpa only [transpose_mul, mul_assoc] using this

theorem rootedSubst_lower (a c d : ℝ) {j k : Fin (K + 1)} (le : j ≤ k) :
    rootedSubst K !![a, 0; c, d] j k = if j = k then a ^ k.1 * d ^ (K - k.1) * √(K.choose k.1) else 0 := by
  rw [rootedSubst, mul_diagonal, substMatrix_apply]
  rcases le.eq_or_lt with rfl | lt
  · simp [_root_.smul_pow, coeff_X_pow_mul', coeff_zero_eq_eval_zero]
  · simp [_root_.smul_pow, coeff_X_pow_mul', lt.ne, lt.not_ge]

theorem exists_triangular_rootedSubst (K : ℕ) {γ : Matrix (Fin 2) (Fin 2) ℝ} {t h : ℝ}
    (gram : γᵀ * γ = !![1, t; t, 1 + t ^ 2]) (len : (2 : ℝ) ^ (h * 2) = 1 + t ^ 2) :
    ∃ R : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ, rootedSubst K γ * (rootedSubst K γ)ᵀ = R * Rᵀ ∧
      (∀ j k, j < k → R j k = 0) ∧ ∀ k, R k k = 2 ^ (h * (K - 2 * k.1)) * √(K.choose k.1) := by
  have pos : (0 : ℝ) < 2 ^ h := by positivity
  rw [Real.rpow_mul zero_le_two, Real.rpow_two] at len
  refine ⟨rootedSubst K !![(2 ^ h)⁻¹, 0; t / 2 ^ h, 2 ^ h], rootedSubst_gram ?_,
    fun j k lt => by rw [rootedSubst_lower _ _ _ lt.le, if_neg lt.ne], fun k => ?_⟩
  · rw [gram]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp <;> linarith
  · rw [rootedSubst_lower _ _ _ le_rfl, if_pos rfl, ← Real.rpow_neg zero_le_two,
      ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos,
      Nat.cast_sub k.is_le]
    ring_nf

end FontaineMazurTheory.Heights
