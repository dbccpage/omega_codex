import Mathlib

namespace ReciprocityAllWeights.LocalGlobalCompatibility.Twist

theorem cyclotomic_congr {Ω Ω' : Type} [Field Ω] [Field Ω'] [CharZero Ω] [CharZero Ω'] [IsAlgClosed Ω] [IsAlgClosed Ω'] (ℓ : ℕ) [Fact ℓ.Prime]
    (e : Ω →+* Ω') {g : Ω ≃+* Ω} {g' : Ω' ≃+* Ω'} (h : ∀ x, e (g x) = g' (e x)) : cyclotomicCharacter Ω ℓ g = cyclotomicCharacter Ω' ℓ g' := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (ℓ ^ n)
  have a := cyclotomicCharacter.spec ℓ g ζ hζ.pow_eq_one
  have b := cyclotomicCharacter.spec ℓ (n := n) g' (e ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  rw [← h, ← map_pow] at b
  have := (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq.1 (a.symm.trans (e.injective b))
  rw [← hζ.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
  simpa using this

open Classical in
theorem trace_smul {E : Type} [Field E] {n : ℕ} {c : E} (ne : c ≠ 0) (A : Matrix (Fin n) (Fin n) E) (U : Submodule E (Fin n → E)) :
    (if h : ∀ v ∈ U, (c • A).mulVecLin v ∈ U then LinearMap.trace E U ((c • A).mulVecLin.restrict h) else 0) =
      c * if h : ∀ v ∈ U, A.mulVecLin v ∈ U then LinearMap.trace E U (A.mulVecLin.restrict h) else 0 := by
  have iff : (∀ v ∈ U, (c • A).mulVecLin v ∈ U) ↔ ∀ v ∈ U, A.mulVecLin v ∈ U := by
    simp only [Matrix.mulVecLin_apply, Matrix.smul_mulVec, U.smul_mem_iff ne]
  by_cases h : ∀ v ∈ U, A.mulVecLin v ∈ U
  · rw [dif_pos h, dif_pos (iff.2 h), ← smul_eq_mul, ← map_smul]
    exact congrArg _ (LinearMap.ext fun v => Subtype.ext (Matrix.smul_mulVec c A v.val))
  · rw [dif_neg h, dif_neg (mt iff.1 h), mul_zero]

theorem cpow_eq (q : ℕ) (d m : ℤ) : (q : ℂ) ^ ((d : ℂ) * ((-m : ℝ) : ℂ)) = ((q : ℂ) ^ d)⁻¹ ^ m := by
  rw [show (d : ℂ) * ((-m : ℝ) : ℂ) = ((-d * m : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast, zpow_mul, zpow_neg]

theorem map_smul_eq {E E' : Type} [Field E] [Field E'] (f : E →+* E') {n : ℕ} (q : ℕ) (d m : ℤ) (A : Matrix (Fin n) (Fin n) E) :
    f.mapMatrix (((q : E) ^ d)⁻¹ ^ m • A) = ((q : E') ^ d)⁻¹ ^ m • f.mapMatrix A := by
  ext i j
  simp

end ReciprocityAllWeights.LocalGlobalCompatibility.Twist
