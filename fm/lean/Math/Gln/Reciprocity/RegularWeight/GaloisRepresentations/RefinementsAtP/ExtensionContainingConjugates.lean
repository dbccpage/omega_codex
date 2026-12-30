import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamFamilies.HodgeTateOperations
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
section

open PadicHodge

namespace SemistableCompatibility
namespace FiniteExtContainingConjugates
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_big {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ PeriodModule.Big H E := by
  obtain ⟨K, fK, hK⟩ := (PadicHodge.trans p).fixed H hH
  refine ⟨IntermediateField.normalClosure ℚ_[p] K (Qp p), inferInstance, fun a ha γ => ?_⟩
  have aK : a ∈ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    exact fun g => ha g (hK ▸ g.2)
  have := AlgHom.fieldRange_le_normalClosure (γ.toAlgHom.comp K.val)
  exact this ⟨⟨a, aK⟩, rfl⟩

end
end FiniteExtContainingConjugates
end SemistableCompatibility
end
section

open PadicHodge
open scoped Classical

namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem theta_holds : SemistableCompatibility.T.Theta p := by
  intro H f γ₀ hH hD _
  obtain ⟨E, fd, hB⟩ := FiniteExtContainingConjugates.exists_big hH
  obtain ⟨E', M, -, fd', Mpos, hall⟩ := PeriodModule.crystallineCharOneEmbedding_of_deRhamLaws p (PhiModuleTheory.T.deRhamBasis_laws p) E H hH hB
  obtain ⟨ψ, cr, -, -, db⟩ := hall γ₀
  refine ⟨M, Mpos, fun M' hM' => ?_⟩
  obtain ⟨k, rfl⟩ := hM'
  have cr' : Crys H (PeriodModule.chL (ψ ^ k)) := PeriodModule.IntegralUnitCharacter.crys_pow H hH ψ cr k
  obtain ⟨A, hA⟩ := (EichlerShimuraIwahori.laws_holds p).ex 1 H (PeriodModule.chL (ψ ^ k)) f hD.1 cr'
  refine ⟨fun g => Units.map (OE E').val.toMonoidHom ((ψ ^ k) g), A 0 0, E', fd', cr',
    fun g _ => ⟨((ψ ^ k) g : OE E').2, ?_⟩, fun γ => ?_, ?_⟩
  · rw [← map_inv]
    exact ((((ψ ^ k) g)⁻¹ : (OE E')ˣ) : OE E').2
  · have d := PeriodModule.IntegralUnitCharacter.deRhamBasis_char_pow ψ γ _ (db γ) k
    have h := PadicHodge.W.HasWeightEigenbasis₂.has ((PhiModuleTheory.T.deRhamBasis_laws p).hb _ _ _ _ d) cr'.1
    rw [show (Finset.univ.val.map ![(k : ℤ) * (if (∀ a : Qp p, (∀ h ∈ H, h a = a) → γ a = γ₀ a) then (M : ℤ) else 0)]) =
      {(k : ℤ) * (if (∀ a : Qp p, (∀ h ∈ H, h a = a) → γ a = γ₀ a) then (M : ℤ) else 0)} by simp] at h
    convert h using 2
    · rfl
    · unfold SameOn
      split_ifs <;> simp_all [mul_comm]
  · have e : Matrix.scalar (Fin 1) (A 0 0) = A := PeriodModule.CharacterGroupOperations.m1_ext (by simp)
    rw [e]
    exact hA

end
end SemistableCompatibility
end
