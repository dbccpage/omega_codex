import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.FirstBlockPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.DeRhamEigenbasis
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.InvariantTransfer
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.ClosedAndOpen
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Derivations
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace IntegralPointValues
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pointToIntegers {E : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (y : PolarisedDeformation.Pt A) (E' : PadicCoeffField p) (hy : ∀ a, y a ∈ E') : A.R →+* PadicHodge.OE E' where
  toFun a := ⟨y a, hy a, LocalLiftingRing.pt_le A y a⟩
  map_one' := Subtype.ext (map_one y)
  map_mul' a b := Subtype.ext (map_mul y a b)
  map_zero' := Subtype.ext (map_zero y)
  map_add' a b := Subtype.ext (map_add y a b)

theorem pointToIntegers_val {E : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (y : PolarisedDeformation.Pt A) (E' : PadicCoeffField p) (hy : ∀ a, y a ∈ E') (a : A.R) :
    ((pointToIntegers A y E' hy a : PadicHodge.OE E') : Qp p) = y a := rfl

end
end IntegralPointValues

theorem finPtEx (p : ℕ) [Fact p.Prime] : FinPtEx p := by
  intro E _ A y
  obtain ⟨F, hF, hyF⟩ := Classicality.CurvePointIntegral.ptInt p E A y inferInstance
  have hy : ∀ a, y a ∈ E ⊔ F := fun a => (le_sup_right : F ≤ E ⊔ F) (LocalLiftingRing.mem_coefficientRing_iff.1 (hyF a)).1
  refine ⟨E ⊔ F, IntegralPointValues.pointToIntegers A y (E ⊔ F) hy, le_sup_left,
    ⟨IntermediateField.finiteDimensional_sup E F, fun a => rfl⟩, fun o => ?_⟩
  rw [IntegralPointValues.pointToIntegers_val]
  exact y.commutes o

end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace CompatibleEmbeddingRestriction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem compatible_restrictEmbedding {E E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') {δ : Γ p}
    {σ : Sg E'} (hc : Cmp δ σ) : Cmp δ (BaseCoefficientField.rs h σ) := fun a => hc (IntermediateField.inclusion h a)

end
end CompatibleEmbeddingRestriction

theorem refinedPointMemEigenlocus_holds (p : ℕ) [Fact p.Prime] : RefinedPointIsPeriodDeRhamPoint p := by
  intro E _ m g f A k P j ρ η kB IsA lo hi y E' x W α ew hI hk hBig hRD hEE' hFin hm h1 hRef hC hew hkB hbox
  have : FiniteDimensional ℚ_[p] E' := hFin.1
  set H := localGaloisComap j k P with hHdef
  set V : Γ p → Matrix (Fin m) (Fin m) (OE E') := fun γ => (ρ (res j γ)).map x with hVdef
  obtain ⟨hRF, hCr, hWs, hinj, A₀, hFm, hcp⟩ := hRef
  have hRL : IsRepL H (mL V) := hRF.1
  have hE : ∀ g ∈ H, ∀ a b, (mL V g).val a b ∈ E' := fun g _ a b => PointMatrixEntries.mL_entry_mem V g a b
  have hn : ∀ g ∈ H, ∀ a b, ‖(mL V g).val a b‖ ≤ 1 := fun g _ a b => PointMatrixEntries.norm_matrixToQpBarRep_le_one V g a b
  set ρ' := WedgeCloseness.lg hRL hE hn with hρ'
  have he : ∀ g ∈ H, mL V g = toL ρ' g := fun g hg => (WedgeCloseness.toQpBarRep_integralModel hRL hE hn g hg).symm
  have hval : ∀ g ∈ H, (ρ' g).val = V g := fun g hg => by
    apply WedgeCloseness.map_inj'
    have e := congrArg Units.val (WedgeCloseness.toQpBarRep_integralModel hRL hE hn g hg)
    change (ρ' g).val.map (OE E').val = _ at e
    rw [e, PointMatrixEntries.matrixToQpBarRep_val V (PointMatrixEntries.unit_at x hm h1 hg)]
  have hBig' : Big H E' := fun a ha γ => hEE' (hBig a ha γ)
  refine ⟨E', hEE', x, hFin, fun o => by rw [hFin.2]; exact y.commutes o, fun i hi1 him => ?_,
    fun δ hA => ⟨hRL, W δ, fun l => hbox δ hA l, (hWs δ).2⟩⟩
  obtain ⟨-, hCc, hCf, hCd⟩ := hC i hi1 him
  have hP := PeriodModule.wCrisK1_of p (PeriodModule.perTr p) (PeriodModule.phiF p) (PeriodModule.ordP p) E' H m g f i ρ'
    (fun γ => Units.map x.toMonoidHom (η i (res j γ))) A₀ α W (ew i) (fun σ => kB i (BaseCoefficientField.rs hEE' σ)) hBig'
    (WedgeCloseness.rp_lg_val hRL hE hn) (WedgeCloseness.crys_congr he hCr) hRD (WedgeCloseness.frobeniusMatrix_congr₄ he hFm) hcp hinj hi1 him hCc hCf
    (fun δ => ⟨(hWs δ).1.monotone, WedgeCloseness.deRhamBasis_congr_of_eqOn hRL.1 he (hWs δ).2⟩) hCd (fun δ => hew i δ hi1 him)
    (fun δ σ hc => hkB i δ _ hi1 him (CompatibleEmbeddingRestriction.compatible_restrictEmbedding hEE' hc))
  obtain ⟨z, hz, hz0⟩ := hP
  have hz' := (PeriodFamilyCongruence.per_congr H (BasePointWedgeDual.wdg_congr_on_subgroup H i hval (fun _ _ => rfl)) _ _ _ z).1 hz
  exact ⟨z, BaseCoefficientField.per_coarse hEE' (kB i) _ (fun _ => rfl) hz', hz0⟩

end PeriodModule
end
