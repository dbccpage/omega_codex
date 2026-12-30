import Gln.Reciprocity.RegularWeight.Statements.WeightChange.LocalBase
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.TwistedDatum

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace NearbyCycles
namespace UniformiserDivisibility
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem coefficientRingConditions_of_uniformiser (fd : FiniteDimensional ℚ_[l] E) (ϖ : OE E)
    (hu : ‖((ϖ : OE E) : Ql l)‖ < 1 ∧ ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) :
    ∃ _ : IsDiscreteValuationRing (OE E), Classicality.CoefficientRingConditions l (OE E) E ϖ := by
  have := PhiModuleTheory.CoefficientIntegersDVR.isDiscreteValuationRing_coeffIntegers₂ E fd
  refine ⟨this, PhiModuleTheory.CoefficientIntegersDVR.coeffIntegers_admissible_of_irreducible E (fun _ => rfl) (fun _ => rfl) fd ϖ ?_⟩
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
  exact le_antisymm (fun o ho => Ideal.mem_span_singleton.2 (hu.2 o (LocalLiftingRing.mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (LocalLiftingRing.mem_lam.2 hu.1))

theorem lam_mem (ϖ : OE E) (hu : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ϖ ∣ o) {A : Type} [CommRing A] [Algebra (OE E) A]
    (I : Ideal A) (h : algebraMap _ A ϖ ∈ I) (o : OE E) (ho : ‖(o : Ql l)‖ < 1) : algebraMap _ A o ∈ I := by
  obtain ⟨c, rfl⟩ := hu o ho
  rw [map_mul]
  exact I.mul_mem_right _ h

theorem dvd_tau [IsDiscreteValuationRing (OE E)] (ϖ : OE E) (hϖ : Irreducible ϖ) {O' : Subring E}
    [IsLocalRing O'] {LB : ChangeOfWeight.LocalDataAtP O'} {LC : Classicality.LocalDataAtPrime l (OE E) E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (y : O')
    (hu : ¬ IsUnit y) : D.oe ϖ ∣ y := by
  have hm : D.oe.symm y ∈ maximalIdeal (OE E) :=
    (IsLocalRing.mem_maximalIdeal _).2 fun h => hu (by simpa using h.map D.oe.toRingHom)
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  exact ⟨D.oe c, by rw [← map_mul, ← hc, RingEquiv.apply_symm_apply]⟩

end UniformiserDivisibility
end NearbyCycles
