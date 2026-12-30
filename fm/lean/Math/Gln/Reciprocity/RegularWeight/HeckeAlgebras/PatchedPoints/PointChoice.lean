import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.SideConditions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.Annihilation
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.TowerBounds
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.CohomologyBounds
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.PointValues
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.UltrametricEstimate
section

open ChangeOfWeight Filter IsLocalRing
open LocalLiftingRing (Cf OE)
open PolarisedDeformation (PS)
open IwahoriModel (Rank)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace NilpotentSideConditions
theorem sideC'_holds : TowerSideConditionsEventualAnnihilation := by
  intro hW hK hGV hBC hBr hTw hSp hTL hIP hCI hFQ hKL hIA hIS hIU hVU hFa hGD hSd iR l iP E L iN iC q U iD iL F Z hF hZ hB 𝒢 h𝒢 o Φ μ D hΦ hD
  obtain ⟨D₀, hD1, hD2⟩ := @FramedDeformation.TowerBoundStatements.familyTowerBounds_of_twLaw_baseRingChange_brF hTL hBC hBr iR l iP E L iN iC q U iD iL F Z hF hZ hB 𝒢 h𝒢 o Φ hΦ
  have hI : Φ.𝒳t.I = maximalIdeal (PS E 2) := hΦ.ext.2.2
  have hm : IsTopologicallyNilpotentOn (maximalIdeal (PS E 2)) D.V := FramedDeformation.WeightSpreadGap.nilpotent_tensor₂ _ _ _ hD.nil
  have hnil : IsTopologicallyNilpotentOn Φ.𝒳t.I D.V := hI ▸ hm
  have t1 := (hTw _ _ _ _ _ _ _ Φ.𝒳t F.Pt IntegralDuality.InvariantDownwardFamily.all IntegralDuality.InvariantDownwardFamily.emp D₀ hD1).1 D.V hnil
  have t2 := (hTw _ _ _ _ _ _ _ Φ.𝒳t F.Pt IntegralDuality.InvariantDownwardFamily.all (bdU L) D₀ hD2).1 D.V hnil
  refine ⟨hF.fd, t2.1, t1.1, fun x hx => t1.2.2.2.2.1 x (PrincipalIdealNilpotence.nilP_span_singleton _ _ hm x hx), fun i => ?_⟩
  obtain ⟨k, hk⟩ := hm i
  filter_upwards [Φ.𝒳t.lim.eventually_ge_atTop k] with n hn
  exact PrincipalIdealNilpotence.kill_q D.V _ _ hI i k _ hn hk
end NilpotentSideConditions
namespace TowerKillingConditions
theorem towerSideConditions_holds : TowerSideConditions := by
  exact NilpotentSideConditions.sideC'_holds
end TowerKillingConditions
end Classicality

end
end
section

noncomputable section
namespace Classicality
namespace CuspidalLimitParts
theorem genericChoiceWithApproximation_holds : GenericChoiceWithApproximation :=
  GenericChoiceAssembly.genericChoiceWithApproximation_of WeightMonotonicity.weightEventuallyMonotone_holds TowerKillingConditions.towerKillingChoice_holds TowerKillingConditions.towerSideConditions_holds CoefficientApproximation.uniformApproximationOnConstants_holds
end CuspidalLimitParts
namespace InteriorCohomologyKernel
theorem asm_holds : Asm := CuspidalLimitParts.asm_of CuspidalLimitParts.genericChoiceWithApproximation_holds CuspidalLimitParts.patchedPointOperatorValues_holds CuspidalLimitParts.cuspLimitOfLevelBound_holds
end InteriorCohomologyKernel
end Classicality
end
end
