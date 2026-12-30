import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.GaloisPointsFromVanishing
import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.LiftsFromVanishing
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.SplitPlaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.MixedLevel
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.OpenParahoric
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.ProPIwahori
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.CuspFormWeightZero
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.FlagStabiliserStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.SphericalGenerators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.FlagStabiliserAnnihilation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.EigenvalueLifting
namespace WeightedShifting
def ParahoricLiftOfFieldBound : Prop := ParahoricDimensionStatement.ParahoricDimension → ParahoricEigenvectorLocalData → QPt → GenericElementAndOperatorSupport₂ → (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.DecompositionForSubsetOfPlaces) → (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.IsotypicVectorsLevelFixed) →
  (∀ [IwahoriModel.Rank], IwahoriLiftingStatements.SphericalVectorsAtMostLine) → UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → IntegralDuality.UnitarySPartExists → ∀ [IwahoriModel.Rank], IwahoriModel.VH.LocalUnitaryEmbeddingUnique → AutomorphicCohomology.CommutingOperatorsNilpotent.EigensystemLiftSplitPlaces → ParahoricGaloisLift
theorem parahoricGaloisLift_van (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) (hL : ParahoricEigenvectorLocalData) (hW : ParahoricLiftOfFieldBound) [IwahoriModel.Rank] : ParahoricGaloisLift :=
  hW parahoricDimension_holds hL qPt_holds qGen_holds (fun [IwahoriModel.Rank] => crDec_holds) (fun [IwahoriModel.Rank] => crIso_holds)
    (fun [IwahoriModel.Rank] => crLine_holds) UnitaryTraceFormula.Top.galW IntegralDuality.unitarySPartExists_holds IwahoriModel.VC.localUnitaryEmbedding_exists
    (AutomorphicCohomology.liftN'_of IwahoriModel.VC.localUnitaryEmbedding_exists (AutomorphicCohomology.lifts_of_van hV).2.2.2.1)
theorem deepLevelInteriorClasses_of_vanishing (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) (hL : ParahoricEigenvectorLocalData) : ∀ n, 0 < n → DeepLevelInteriorClasses n :=
  dIntXOf_holds (intLoG_van hV) satakeSiegelParahoric_holds (fun [IwahoriModel.Rank] => parahoricGaloisLift_van hV hL parahoricGaloisLift_implication_holds) (unitaryParahoricActionExists_of (parOf_holds kOneOperatorsCommute_holds₂)) IntegralDuality.finTop_holds geometricDatumTaylorWiles_holds
theorem deepLevelAllClasses_of_vanishing (hV : ∀ [IwahoriModel.Rank], UnitaryVanishing.Van) (hL : ParahoricEigenvectorLocalData)  : ∀ n, 0 < n → DeepLevelAllClasses n :=
  deepXOf_holds flagStabiliserKilledByPower_main (deepLevelInteriorClasses_of_vanishing hV hL) IntegralDuality.bdK nilI_holds IntegralDuality.shP IntegralDuality.partGL flagStd_holds
end WeightedShifting
