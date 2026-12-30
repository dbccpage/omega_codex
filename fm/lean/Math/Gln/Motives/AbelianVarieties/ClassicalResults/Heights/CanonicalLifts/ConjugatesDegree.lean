import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalLifts.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.ComplexAutomorphisms

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
open ShtukaTheory.Abelian (Qbar)
open IntermediateField Cardinal

theorem aOrbit : AOrbit := by
  classical
  intro ι _ K _ y S h
  let e : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
  have int (i : ι) : IsIntegral ℚ (y i) := by
    refine (CanonicalThetaHeight.complexAutomorphismExtension_holds.2.1 e _).2 (CanonicalThetaHeight.complexAutomorphismExtension_holds.2.2 e _ ((S.finite_toSet.image fun v => v i).subset ?_))
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨_, h τ fun a ha => ?_, rfl⟩
    obtain ⟨b, rfl⟩ := (CanonicalThetaHeight.complexAutomorphismExtension_holds.2.1 e a).1 ((IsIntegral.of_finite ℚ (⟨a, ha⟩ : K)).map K.val)
    exact hτ b
  refine ⟨finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact int i), ?_⟩
  let L : IntermediateField K ℂ := adjoin K (Set.range y)
  have : FiniteDimensional K L := finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (int i).tower_top)
  have fin : FiniteDimensional ℚ L := Module.Finite.trans K L
  have mem (i : ι) : y i ∈ L := subset_adjoin _ _ ⟨i, rfl⟩
  have cL : #L ≤ ℵ₀ := by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ L
  have card : Module.finrank K L ≤ S.card := by
    rw [← AlgHom.card K L ℂ, ← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun φ i => φ ⟨y i, mem i⟩) (fun φ _ => ?_) fun φ _ ψ _ k => ?_
    · obtain ⟨τ, hτ⟩ := CanonicalThetaHeight.SteinitzComplexAutomorphisms.exists_ringEquiv (algebraMap L ℂ) φ.toRingHom (algebraMap L ℂ).injective φ.toRingHom.injective
        cL CanonicalThetaHeight.SteinitzComplexAutomorphisms.uncountable rfl
      have := h τ fun a ha => (hτ (algebraMap K L ⟨a, ha⟩)).trans (φ.commutes ⟨a, ha⟩)
      have eq : τ ∘ y = fun i => φ ⟨y i, mem i⟩ := funext fun i => hτ ⟨y i, mem i⟩
      rw [eq] at this
      exact this
    · refine adjoin_algHom_ext K ?_
      rintro _ ⟨i, rfl⟩
      exact congrFun k i
  have : FiniteDimensional ℚ (L.restrictScalars ℚ) := fin
  have le : adjoin ℚ (Set.range y) ≤ L.restrictScalars ℚ := adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact mem i)
  calc _ ≤ Module.finrank ℚ (L.restrictScalars ℚ) := finrank_le_of_le_right le
    _ = Module.finrank ℚ K * Module.finrank K L := (Module.finrank_mul_finrank ℚ K L).symm
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ card

end AbelianMotives.ClassicalResults₂.CanonicalLiftHeight
