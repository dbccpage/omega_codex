import Gln.Results.Clauses.AbelianVarieties.Statements.AdjointTrace

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix Polynomial

namespace MAdjoint

theorem exists_matrix (P : ℤ[X]) (hP : P.Monic) :
    ∃ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℚ), M.charpoly = P.map (Int.castRingHom ℚ) := by
  have hm : (P.map (Int.castRingHom ℚ)).Monic := hP.map _
  refine ⟨_, Algebra.leftMulMatrix (AdjoinRoot.powerBasis hm.ne_zero).basis (AdjoinRoot.powerBasis hm.ne_zero).gen, ?_⟩
  rw [charpoly_leftMulMatrix, AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hm.ne_zero, hm.leadingCoeff]
  simp

theorem eval_mul_det {k : Type} [Field k] {n : ℕ} (F : Matrix (Fin n) (Fin n) k) (hF : F.det ≠ 0) (j : ℕ) (g : ℤ[X]) (t : ℤ) :
    (F.det) ^ j * eval (t : k) (-(F⁻¹ ^ j * aeval F g)).charpoly = (aeval F (C t * X ^ j + g)).det := by
  have h1 : F ^ j * F⁻¹ ^ j = 1 := by
    have hc : Commute F F⁻¹ := by
      rw [Commute, SemiconjBy, mul_nonsing_inv _ (Ne.isUnit hF), nonsing_inv_mul _ (Ne.isUnit hF)]
    rw [← hc.mul_pow, mul_nonsing_inv _ (Ne.isUnit hF), one_pow]
  rw [Matrix.eval_charpoly, ← det_pow, ← det_mul, sub_neg_eq_add, mul_add, ← mul_assoc, h1, one_mul]
  congr 1
  have : (Matrix.scalar (Fin n) (t : k)) = (t : Matrix (Fin n) (Fin n) k) := map_intCast _ t
  rw [this, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_intCast, (Int.cast_commute t (F ^ j)).eq]

theorem det_aeval_eq (h : St_det_aeval) (P : ℤ[X]) {k : Type} [Field k] [CharZero k] {n m : ℕ} (F : Matrix (Fin n) (Fin n) k)
    (M : Matrix (Fin m) (Fin m) ℚ) (hF : F.charpoly = P.map (Int.castRingHom k)) (hM : M.charpoly = P.map (Int.castRingHom ℚ)) (H : ℤ[X]) :
    (aeval F H).det = algebraMap ℚ k (aeval M H).det := by
  apply (algebraMap k (AlgebraicClosure k)).injective
  rw [← IsScalarTower.algebraMap_apply, h k (AlgebraicClosure k) n F H, h ℚ (AlgebraicClosure k) m M H, hF, hM, aroots_def, aroots_def,
    Polynomial.map_map, Polynomial.map_map,
    Subsingleton.elim ((algebraMap k (AlgebraicClosure k)).comp (Int.castRingHom k)) ((algebraMap ℚ (AlgebraicClosure k)).comp (Int.castRingHom ℚ))]

theorem charpoly_eq (h : St_det_aeval) (P : ℤ[X]) {k : Type} [Field k] [CharZero k] {n m : ℕ} (F : Matrix (Fin n) (Fin n) k)
    (M : Matrix (Fin m) (Fin m) ℚ) (hF : F.charpoly = P.map (Int.castRingHom k)) (hM : M.charpoly = P.map (Int.castRingHom ℚ))
    (hd : F.det ≠ 0) (j : ℕ) (g : ℤ[X]) :
    (-(F⁻¹ ^ j * aeval F g)).charpoly = (-(M⁻¹ ^ j * aeval M g)).charpoly.map (algebraMap ℚ k) := by
  have hX : F.det = algebraMap ℚ k M.det := by simpa using det_aeval_eq h P F M hF hM X
  have hM0 : M.det ≠ 0 := fun h0 => hd (by rw [hX, h0, map_zero])
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Int.cast_injective (α := k))).mono ?_
  rintro _ ⟨t, rfl⟩
  apply mul_left_cancel₀ (pow_ne_zero j hd)
  rw [eval_mul_det F hd, det_aeval_eq h P F M hF hM, ← eval_mul_det M hM0, map_mul, map_pow, ← hX, ← map_intCast (algebraMap ℚ k) t,
    eval_map_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval]

end MAdjoint

theorem adjoint_trace (h₁ : St_det_aeval) : St_adjoint_trace := by
  intro P Q j a b hP hQ
  obtain ⟨m, M, hM⟩ := MAdjoint.exists_matrix P hP
  refine ⟨(-(M⁻¹ ^ j * aeval M ((C a * X ^ j + C (b * Q ^ j)) * (C a + C b * X ^ j) : ℤ[X]))).charpoly, ?_⟩
  intro k _ _ n Ψ F hΨ hF hc
  have hd : F.det ≠ 0 := by
    intro h0
    have h2 := congrArg det hF
    rw [det_mul, h0, mul_zero, ← Nat.cast_smul_eq_nsmul k, det_smul] at h2
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')) hΨ h2.symm
  have hpow : ∀ i : ℕ, (F ^ i)ᵀ * Ψ * F ^ i = (Q : k) ^ i • Ψ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have : (F ^ (i + 1))ᵀ * Ψ * F ^ (i + 1) = Fᵀ * ((F ^ i)ᵀ * Ψ * F ^ i) * F := by
        rw [pow_succ, transpose_mul]; simp only [mul_assoc]
      rw [this, ih, mul_smul_comm, smul_mul_assoc, hF, ← Nat.cast_smul_eq_nsmul k, smul_smul, pow_succ]
  have hcm : Commute F F⁻¹ := by
    rw [Commute, SemiconjBy, mul_nonsing_inv _ (Ne.isUnit hd), nonsing_inv_mul _ (Ne.isUnit hd)]
  have h1 : F ^ j * F⁻¹ ^ j = 1 := by rw [← hcm.mul_pow, mul_nonsing_inv _ (Ne.isUnit hd), one_pow]
  have h2 : F⁻¹ ^ j * F ^ j = 1 := by rw [← hcm.symm.mul_pow, nonsing_inv_mul _ (Ne.isUnit hd), one_pow]
  have hadj : (F ^ j)ᵀ * Ψ = Ψ * ((Q : k) ^ j • F⁻¹ ^ j) := by
    rw [mul_smul_comm, ← smul_mul_assoc, ← hpow j, mul_assoc _ (F ^ j), h1, mul_one]
  have htr : ((Q : k) ^ j • F⁻¹ ^ j).trace = (F ^ j).trace := by
    have : (Q : k) ^ j • F⁻¹ ^ j = Ψ⁻¹ * ((F ^ j)ᵀ * Ψ) := by
      rw [hadj, ← mul_assoc, nonsing_inv_mul _ (Ne.isUnit hΨ), one_mul]
    rw [this, trace_mul_comm, mul_assoc, mul_nonsing_inv _ (Ne.isUnit hΨ), mul_one, trace_transpose]
  have hu : F⁻¹ ^ j * aeval F ((C a * X ^ j + C (b * Q ^ j)) * (C a + C b * X ^ j) : ℤ[X]) =
      ((a : k) • 1 + (b : k) • ((Q : k) ^ j • F⁻¹ ^ j)) * ((a : k) • 1 + (b : k) • F ^ j) := by
    have hz : ∀ (z : ℤ), algebraMap ℤ (Matrix (Fin n) (Fin n) k) z = (z : k) • 1 := fun z => by
      rw [Algebra.algebraMap_eq_smul_one, Int.cast_smul_eq_zsmul]
    rw [map_mul, ← mul_assoc]
    simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, hz, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, h2, mul_one, _root_.smul_pow, one_pow,
      Int.cast_natCast, smul_smul, mul_comm ((Q : k) ^ j) (b : k)]
  refine ⟨_, ?_, MAdjoint.charpoly_eq h₁ P F M hc hM hd j _, ?_⟩
  · rw [hu, ← Int.cast_smul_eq_zsmul k a, ← Int.cast_smul_eq_zsmul k b, ← mul_assoc]
    congr 1
    rw [transpose_add, transpose_smul, transpose_smul, transpose_one, add_mul, smul_mul_assoc, smul_mul_assoc, hadj, mul_add, one_mul,
      mul_smul_comm (a : k), mul_one, mul_smul_comm (b : k)]
  · rw [hu]
    generalize hG : (Q : k) ^ j • F⁻¹ ^ j = G at htr
    have hGF : G * F ^ j = (Q : k) ^ j • 1 := by rw [← hG, smul_mul_assoc, h2]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hGF, trace_add, trace_smul, htr, trace_one, Fintype.card_fin,
      smul_eq_mul]
    ring

end MainClauses.AbelianCuspForms
