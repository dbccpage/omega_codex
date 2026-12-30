import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Statements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.VersalFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PointsOfBaseCoords

theorem eval_co {g d : ℕ} (U : Univ g d) {K : Type} [Field K] [CharZero K] (φ : U.R →+* K) (p : MvPolynomial (Fin U.m) ℤ) :
    MvPolynomial.aeval (U.co φ) (MvPolynomial.map (Int.castRingHom ℚ) p) = φ (Ideal.Quotient.mk _ p) := by
  have h : ((MvPolynomial.aeval (U.co φ) : MvPolynomial (Fin U.m) ℚ →ₐ[ℚ] K) : MvPolynomial (Fin U.m) ℚ →+* K).comp
      (MvPolynomial.map (Int.castRingHom ℚ)) = φ.comp (Ideal.Quotient.mk _) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [Univ.co]
  exact RingHom.congr_fun h p

end PointsOfBaseCoords

theorem on : LOn := by
  intro g d U
  refine ⟨fun S _ φ ψ h => ?_, fun K _ _ => ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun O φ hφ => ?_⟩⟩
  · exact Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => congrFun h i)
  · refine ⟨Ideal.Quotient.lift U.I (((MvPolynomial.aeval x : MvPolynomial (Fin U.m) ℚ →ₐ[ℚ] K) : MvPolynomial (Fin U.m) ℚ →+* K).comp
      (MvPolynomial.map (Int.castRingHom ℚ))) fun p hp => hx _ (Ideal.le_radical (Ideal.mem_map_of_mem _ hp)), ?_⟩
    funext i
    refine (Ideal.Quotient.lift_mk U.I _ _).trans ?_
    simp
  · rintro ⟨φ, rfl⟩ f ⟨n, hn⟩
    have hle : U.I.map (MvPolynomial.map (Int.castRingHom ℚ)) ≤
        RingHom.ker (MvPolynomial.aeval (U.co φ) : MvPolynomial (Fin U.m) ℚ →ₐ[ℚ] K) := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      rw [Ideal.mem_comap, RingHom.mem_ker, PointsOfBaseCoords.eval_co, Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
    have h0 := RingHom.mem_ker.1 (hle hn)
    rw [map_pow] at h0
    exact eq_zero_of_pow_eq_zero h0
  · have hall : ∀ r, φ r ∈ O := by
      intro r
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
      induction p using MvPolynomial.induction_on with
      | C a =>
        have : φ (Ideal.Quotient.mk U.I (MvPolynomial.C a)) = (a : K) :=
          eq_intCast (φ.comp ((Ideal.Quotient.mk U.I).comp MvPolynomial.C)) a
        rw [this]
        exact intCast_mem O a
      | add p q hp hq =>
        rw [map_add, map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        exact mul_mem hp (hφ i)
    exact ⟨φ.codRestrict O hall, RingHom.ext fun _ => rfl⟩

end AbelianMotives.ClassicalResults₂.VersalFamily
