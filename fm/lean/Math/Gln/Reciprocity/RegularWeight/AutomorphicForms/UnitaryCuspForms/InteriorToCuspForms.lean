import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.SplitPlacesChebotarev
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.PowersOfSequenceIdeals
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.IwahoriHeckeIdentity
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.BlockScalar
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCuspForms.Level
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.TowerBounds
import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.EigenvalueSpread
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.NullIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.PatchedPoints.PointChoice
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.CommutationModuloIdeal
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.InducedModule
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeValues.FullSymmetricFunctions
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.ApproximatePoints
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Weights.WeightComparison
import Gln.Reciprocity.RegularWeight.Families.SiegelStratum.VanishingAtPrimes
import Gln.Reciprocity.RegularWeight.Families.Classicality.ConeAnnihilation
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.KernelOperators.Existence

namespace Classicality
namespace UnitTorsionInputs
open InteriorCohomologyKernel
theorem wtOf : WtOf := @UnitaryWeightComparison.wtOf_of @PadicWeightAtPlace.inEx_holds @PadicWeightAtPlace.weightCongruentOneAtDeepLevel_holds @PadicWeightAtPlace.unitaryWeightDescription_holds
theorem uCusp' (hC : T.ClS) (hS : T.IntSh) (hI : T.LevelIsInducedModule) (hV : T.UnitaryCohomologyVanishing) (hL : NonPolarizableAndCovers.IwahoriRefinements) (hG : ∀ [IwahoriModel.Rank], T.IwahoriGaloisDeterminant)
    (h2 : InteriorClassKillingTransfer) (h3 : KernelModuleIsInducedOfKernelLaw) : T.UCusp := by
  have hN : SingleLevelBound := @levNOfR_holds @NearbyCycles.kernelsCommute_holds @NearbyCycles.kernelModuleExists_holds @h2 @h3
  have hv : Lev := @asm_holds @wtOf @kerEx_holds @hN @genVal towerBaseRingChange_holds brF_holds ShMain.twOf
  have hc : Cls := @interiorCohomology_statement_of_baseRingChange towerBaseRingChange_holds brF_holds uFacts_holds
  have hs : SpreadNz := @eigenvalue_spread_of_nonzero_values @ApZ_holds
  exact @CuspidalPointAssembly.uCusp_of @hc @hs @hv towerLongExactSequence_holds twLaw_holds ShMain.twOf coef_holds intPt coneInt_holds finiteQuotient_holds
    hC monoA_holds monoF_holds intCl_holds kerLaw_holds intAdj hS @hI @hV (iwahoriHeckeIdentity_of_refinements hL) @hG sidonMultisetUnique_holds
end UnitTorsionInputs
end Classicality
