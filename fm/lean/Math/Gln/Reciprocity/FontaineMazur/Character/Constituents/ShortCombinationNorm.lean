import Gln.Reciprocity.FontaineMazur.Character.Lattice.DigitBase

open NumberField

namespace FontaineMazurTheory.Character

variable {ι : Type} [Fintype ι]

theorem exists_dvd_intCast {R : Type} [CommRing R] [IsDomain R] [CharZero R] {b : ι → R} (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ C d : ℕ, ∀ (A : ℤ) (a : ι → ℤ), (∀ i, |a i| ≤ A) → ∑ i, a i • b i ≠ 0 →
      ∃ N : ℤ, N ≠ 0 ∧ |N| ≤ C * A ^ d ∧ ∑ i, a i • b i ∣ N := by
  classical
  let S := Algebra.adjoin ℤ (Set.range b)
  have : Module.Finite ℤ S := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range b) (Set.forall_mem_range.2 hb)
  obtain ⟨d, e⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := S)
  let b' (i) : S := ⟨b i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain ⟨C, hC⟩ := Finite.exists_le fun x : ι × Fin d × Fin d => (Algebra.leftMulMatrix e (b' x.1) x.2.1 x.2.2).natAbs
  refine ⟨d.factorial * (Fintype.card ι * C) ^ d, d, fun A a ha ne => ?_⟩
  have eq : ∑ i, a i • b i = S.val (∑ i, a i • b' i) := by simp [b']
  have entry (j k) : |Algebra.leftMulMatrix e (∑ i, a i • b' i) j k| ≤ Fintype.card ι * (A * C) := by
    simp only [map_sum, map_zsmul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (A * C) fun i _ => ?_).trans (by simp))
    rw [abs_mul]
    exact mul_le_mul (ha i) (by rw [Int.abs_eq_natAbs]; exact_mod_cast hC (i, j, k)) (abs_nonneg _) ((abs_nonneg _).trans (ha i))
  rw [eq] at ne ⊢
  generalize ∑ i, a i • b' i = x at ne entry
  refine ⟨Algebra.norm ℤ x, (Algebra.norm_ne_zero_iff_of_basis e).2 fun h => ne (by simp [h]), ?_, ?_⟩
  · rw [Algebra.norm_eq_matrix_det e]
    refine (Matrix.det_le (abv := .abs) entry).trans_eq ?_
    simp; ring
  · have root : (Algebra.leftMulMatrix e x).charpoly.aeval x = 0 := Algebra.leftMulMatrix_injective e (by
      rw [← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly, map_zero])
    have := map_dvd (Polynomial.aeval x) (Polynomial.X_dvd_sub_C (p := (Algebra.leftMulMatrix e x).charpoly))
    rw [map_sub, root, zero_sub, dvd_neg, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [Algebra.norm_eq_matrix_det e, Matrix.det_eq_sign_charpoly_coeff, Int.cast_mul]
    exact Dvd.dvd.mul_left (by simpa using map_dvd S.val this) _

theorem two_pow_le_of_gen_pow_dvd (B : Boxes.Base) {N : ℤ} (ne : N ≠ 0) {n : ℕ} (h : B.gen ^ n ∣ N) : 2 ^ n ≤ |N| := by
  obtain ⟨a, ha⟩ := (B.gen_pow_dvd_iff (a := N) (n := n)).1 (by simpa)
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm (α := a) (by rintro rfl; simp [ne] at ha)
  have two : 2 ≤ ‖σ B.ϖ‖ := B.two_le (.mk σ)
  have : |(N : ℝ)| = ‖σ B.ϖ‖ ^ n * ‖σ a‖ := by simpa using congrArg (fun x : 𝓞 B.E => ‖σ x‖) ha
  rify
  grw [this, ← two, ← hσ, mul_one]

theorem exists_eq_zero_of_norm_le {ℓ : ℕ} [Fact ℓ.Prime] (B : AdicBase ℓ) {b : ι → PadicAlgCl ℓ} (hb : ∀ i, IsIntegral ℤ (b i))
    (independent : LinearIndependent ℤ b) : ∃ C : ℕ, ∀ k > 0, ∀ a : ι → ℤ, (∀ i, |a i| ≤ 2 ^ k) →
      ‖∑ i, a i • b i‖ ≤ ‖B.toCl B.gen‖ ^ (C * k) → a = 0 := by
  obtain ⟨b', rfl⟩ : ∃ b' : ι → 𝓞 (PadicAlgCl ℓ), b = fun i => algebraMap _ _ (b' i) := ⟨fun i => ⟨b i, hb i⟩, rfl⟩
  have : CharZero (𝓞 (PadicAlgCl ℓ)) := (algebraMap _ (PadicAlgCl ℓ)).charZero
  obtain ⟨C, d, h⟩ := exists_dvd_intCast fun i => RingOfIntegers.isIntegral (b' i)
  refine ⟨C + d, fun k pos a ha small => funext (Fintype.linearIndependent_iff.1 independent a ?_)⟩
  simp only [← map_zsmul, ← map_sum] at small ⊢
  by_contra ne
  obtain ⟨N, ne, le, y, eq⟩ := h _ a ha fun e => ne (by rw [e, map_zero])
  refine ((two_pow_le_of_gen_pow_dvd B.toBase ne (n := (C + d) * k) (B.dvd_iff.2 ?_)).trans le).not_gt ?_
  · rw [map_intCast, ← map_intCast (algebraMap (𝓞 (PadicAlgCl ℓ)) (PadicAlgCl ℓ)), eq, map_mul, norm_mul,
      map_pow, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Adic.norm_integer_le (.id _) y)).trans small
  rw [add_mul, pow_add, pow_mul' 2 d]
  gcongr
  exact_mod_cast (Nat.le_mul_of_pos_right C pos).trans_lt Nat.lt_two_pow_self

end FontaineMazurTheory.Character
