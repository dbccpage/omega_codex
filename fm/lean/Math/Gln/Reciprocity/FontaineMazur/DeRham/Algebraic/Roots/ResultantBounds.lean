import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.Defs

open Polynomial Finset

namespace FontaineMazurTheory.DeRham.Algebraic.Roots

variable {f g y : ℤ[X]} {D β β' : ℕ}

theorem polyBox_mono (h : f ∈ polyBox D β) (le : β ≤ β') : f ∈ polyBox D β' :=
  ⟨h.1, fun i => (h.2 i).trans (pow_le_pow_right₀ one_le_two le)⟩

theorem mahlerMeasure_le (h : f ∈ polyBox D β) : (f.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ D * 2 ^ β := by
  refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
  rw [sum_over_range' _ (by simp) D (natDegree_map_le.trans_lt h.1)]
  refine (sum_le_card_nsmul _ _ (2 ^ β) fun i _ => ?_).trans ?_
  · simp only [coeff_map, eq_intCast, Complex.norm_intCast]; exact_mod_cast h.2 i
  · rw [card_range, nsmul_eq_mul]; gcongr; exact_mod_cast D.lt_two_pow_self.le

theorem mem_polyBox_of_dvd (hy : y ∈ polyBox D β) (hg : g ∈ polyBox D β) (ne : y * g ≠ 0) (dvd : f ∣ y * g)
    (lt : f.natDegree < D) (le : D ≤ β) : f ∈ polyBox D (5 * β) := by
  obtain ⟨h, eq⟩ := dvd
  refine ⟨lt, fun i => ?_⟩
  have key := norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (f.map (Int.castRingHom ℂ)) _
    (one_le_mahlerMeasure_of_ne_zero (right_ne_zero_of_mul (eq ▸ ne)))
  rw [← Polynomial.map_mul, ← eq, Polynomial.map_mul, mahlerMeasure_mul] at key
  have choose : ((f.map (Int.castRingHom ℂ)).natDegree.choose i : ℝ) ≤ 2 ^ D :=
    mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (natDegree_map_le.trans lt.le))
  have := mahlerMeasure_nonneg (g.map (Int.castRingHom ℂ))
  grw [mahlerMeasure_le hy, mahlerMeasure_le hg, choose, pow_le_pow_right₀ (one_le_two (α := ℝ)) le] at key
  simp only [coeff_map, eq_intCast, Complex.norm_intCast] at key
  have : (2 : ℝ) ^ D ≤ 2 ^ β := pow_le_pow_right₀ one_le_two le
  rify; grw [key, this, this]; exact le_of_eq (by ring)

theorem derivative_mem_polyBox (h : f ∈ polyBox D β) : derivative f ∈ polyBox D (β + D) := by
  refine ⟨by have := natDegree_derivative_le f; have := h.1; omega, fun i => ?_⟩
  rw [coeff_derivative, abs_mul, pow_add]
  by_cases lt : i + 1 < D
  · gcongr
    · exact h.2 _
    · rw [abs_of_nonneg (by positivity)]; exact_mod_cast (lt.trans D.lt_two_pow_self).le
  · rw [coeff_eq_zero_of_natDegree_lt (by have := h.1; omega)]; simp

theorem abs_resultant_le (hf : f ∈ polyBox D β) (hg : g ∈ polyBox D β) (le : D ≤ β) :
    |f.resultant g| ≤ 2 ^ (6 * β ^ 2) := by
  have key := Matrix.det_le (A := f.sylvester g f.natDegree g.natDegree) (abv := .abs) (x := 2 ^ β) fun i j => by
    induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> simp [hf.2, hg.2]
  have : f.natDegree + g.natDegree ≤ 2 * β := by have := hf.1; have := hg.1; omega
  refine key.trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul]
  generalize f.natDegree + g.natDegree = n at this
  norm_cast
  calc _ ≤ (2 ^ n) ^ n * (2 ^ β) ^ n := by
        gcongr; exact n.factorial_le_pow.trans (Nat.pow_le_pow_left n.lt_two_pow_self.le _)
    _ ≤ _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith)

theorem irreducible_map (h : Irreducible f) (pos : 0 < f.natDegree) : Irreducible (f.map (algebraMap ℤ ℚ)) :=
  (h.isPrimitive pos.ne').irreducible_iff_irreducible_map_fraction_map.1 h

theorem resultant_ne_zero (h : Irreducible f) (pos : 0 < f.natDegree) (not : ¬f ∣ g) : f.resultant g ≠ 0 := by
  have key := Polynomial.resultant_ne_zero _ (g.map (algebraMap ℤ ℚ)) ((irreducible_map h pos).coprime_iff_not_dvd.2
    fun dvd => not ((h.isPrimitive pos.ne').dvd_of_fraction_map_dvd_fraction_map dvd))
  have inj := (algebraMap ℤ ℚ).injective_int
  rw [resultant_map_map, natDegree_map_eq_of_injective inj, natDegree_map_eq_of_injective inj] at key
  simpa using key

theorem cast_resultant_eq_zero {A : Type*} [CommRing A] {z : A} (pos : 0 < f.natDegree) (hf : aeval z f = 0)
    (hg : aeval z g = 0) : ((f.resultant g : ℤ) : A) = 0 := by
  obtain ⟨a, b, -, -, eq⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl (.inl pos.ne')
  simpa [hf, hg] using congr(aeval z $eq).symm

end FontaineMazurTheory.DeRham.Algebraic.Roots
