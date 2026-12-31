import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.CohomologyBounds
section

open ChangeOfWeight Filter IsLocalRing
open PolarisedDeformation (PS)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation
namespace ZeroModuleNilpotent
def zeroFilteredModule (A Δ : Type) [CommRing A] [Monoid Δ] : ChangeOfWeight.ProfiniteCoefficientModule A Δ where
  X := PUnit
  act := 1
  F _ := ⊤
  anti _ _ _ := le_rfl
  stab _ _ _ _ := Submodule.mem_top
  fin _ := inferInstance

theorem zeroFilteredModule_nilpotent {A Δ : Type} [CommRing A] [Monoid Δ] (I : Ideal A) : Classicality.IsTopologicallyNilpotentOn I (zeroFilteredModule A Δ) :=
  fun _ => ⟨0, le_top⟩
end ZeroModuleNilpotent

theorem TowerBoundStatements.familyTowerBounds_of_twLaw_baseRingChange_brF (hT : Classicality.T.TwLaw) (hB : Classicality.T.TowerBaseRingChange) (hF : Classicality.T.BrF) : FramedDeformation.TowerBoundStatements.FamilyTowerBounds := by
  intro _ l _ E L _ _ q U _ _ F Z hFo hZo hZB 𝒢 h𝒢 o Φ hΦ
  obtain ⟨hx, hbij, hI⟩ := hΦ.ext
  obtain ⟨D, h1, h2⟩ := hZB.uu
  have key := fun {Y : Type} [MulAction (IwahoriModel.VH.UUq L) Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily (IwahoriModel.VH.UUq L) Y) =>
    (hB hT _ _ _ _ Y _ _ Z.Pkt.𝒟 F.Pt 𝒜 ℬ (PS E 2) Φ.𝒳t Φ.et (ZeroModuleNilpotent.zeroFilteredModule _ _) hx hbij
      (ZeroModuleNilpotent.zeroFilteredModule_nilpotent _)).1 D
  refine ⟨D, (hF _ _ _ _ _ _ _ Φ.𝒳t F.Pt _ _).1 D (key _ _ h1), (hF _ _ _ _ _ _ _ Φ.𝒳t F.Pt _ _).1 D (key _ _ h2)⟩
end FramedDeformation

end
end
section

set_option linter.unusedVariables false
namespace Classicality
theorem interiorCohomology_statement_of_baseRingChange (hB : T.TowerBaseRingChange) (hF : T.BrF) (hU : TwoVariableRingFacts.UFacts) : InteriorCohomologyKernel.Cls := by
  intro h1 h2
  exact FramedDeformation.InteriorCohomologyFromTowerBounds.cls_of FramedDeformation.TowerBoundStatements.powerSeriesEvalAtPrimePow_holds (FramedDeformation.TowerBoundStatements.familyTowerBounds_of_twLaw_baseRingChange_brF h2 hB hF) hU h1 h2
end Classicality
end
