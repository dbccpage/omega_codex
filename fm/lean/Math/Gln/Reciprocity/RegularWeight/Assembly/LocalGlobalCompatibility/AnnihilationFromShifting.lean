import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.ParametricShiftingStatements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.FlagStabiliserAnnihilation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.WeakApproximation
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.TopDegreeVanishing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.FlagStabiliserStatements
import Gln.Reciprocity.RegularWeight.NumberFields.Places.SplitEmbeddings
import Gln.Reciprocity.RegularWeight.Assembly.LocalGlobalCompatibility.GaloisPointsFromVanishing
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Surjectivity
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.TaylorWilesData
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DegreeShifting.LocalBoxes
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.DefiniteGroupConstituents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.RingComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ModuleAnnihilation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.MultisetOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.ScalarOnCohomology
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.PurityBound
import Gln.Reciprocity.RegularWeight.NumberFields.Places.ComplexConjugation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.HeckeEigenvalues
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.GramBound
section
namespace WeightedShifting
theorem dnS_main : DnS := dnS_holds placeProjectionOrbitDecomposition_holds
theorem killAOf_holds (hG : ∀ n, 0 < n → DeepLevelClassesAllTwists n) (hA : DnA) : KillAOf :=
  fun hHG hDX hTQ hTF hNu hAQ hAG hMC hTV hDQ hDS hGO =>
    AnnihilationAssembly.idealPowersAnnihilateCohomology_of_actions hG hA hHG hDX hTQ hTF hNu hAQ hAG hMC hTV hDQ hDS hGO
theorem idealPowersAnnihilateCohomology_of_interior (hH : ∀ n, 0 < n → HGx n) (hI : ∀ n, 0 < n → DeepLevelInteriorClasses n) (hM : ModCore) (hO : GoodOf) : IdealPowersAnnihilateCohomology :=
  killAOf_holds (deepG_of hI) dnA_holds hH (deepX_of hI) twQ_holds twF_holds (NormCharacterExistence.nuEx_holds NormCongruenceProof.normCg_holds)
    glTaylorWilesActionExists_holds actG_holds hM topDegreeVanishing_holds dnQ_holds dnS_main hO
end WeightedShifting
end
section
namespace WeightedShifting
theorem deepX_of_int (hI : ∀ n, 0 < n → DeepLevelInteriorClasses n) : ∀ n, 0 < n → DeepLevelAllClasses n :=
  deepXOf_holds (flagStabiliserKilledByPower_main) hI IntegralDuality.bdK nilI_holds IntegralDuality.shP IntegralDuality.partGL flagStd_holds
theorem idealPowersAnnihilateCohomology_of_deepLevel (hH : ∀ n, 0 < n → HGx n) (hX : ∀ n, 0 < n → DeepLevelAllClasses n) : IdealPowersAnnihilateCohomology :=
  (killAOf_holds) (fun n hn => (deepGOf_holds) twK_main n hn (hX n hn)) (dnA_holds) hH hX twQ_holds twF_holds
    (NormCharacterExistence.nuEx_holds NormCongruenceProof.normCg_holds) glTaylorWilesActionExists_holds actG_holds (modcore_of cohomologyModelComparison_holds) topDegreeVanishing_holds (dnQ_holds) (dnS_main) (goodOf_holds)
theorem dSp_of (hK : IdealPowersAnnihilateCohomology) (hP : WeightedPointsKillIdeal) : DSp :=
  (degreeShiftingOfInputs_holds₂) hK hP (pulll_holds) (central_action_unitary_holds) (genBd_main) (heckeEigenvalueValues_holds) (localBoxExists_holds) (sepTh_holds) thetaH_holds taylorWilesData_transfer_holds
theorem degreeShiftingLocalGlobalCharpoly_of_hGx (hH : ∀ n, 0 < n → HGx n) (hI : ∀ n, 0 < n → DeepLevelInteriorClasses n) (hP : WeightedPointsKillIdeal) : NormFunctor.DegreeShiftingLocalGlobalCharpoly :=
  dslgcofp_holds (dSp_of (idealPowersAnnihilateCohomology_of_deepLevel hH (deepX_of_int hI)) hP) FramedDeformation.CrystallineBox.crystallineAnyWeight₂
theorem iwahoriSemistableGaloisRep_of_hGx_autB (hH : ∀ n, 0 < n → HGx n) (hI : ∀ n, 0 < n → DeepLevelInteriorClasses n) (hP : WeightedPointsKillIdeal) (hA : SemistableCompatibility.T.IwahoriCuspFormGaloisRep) : SemistableCompatibility.T.IwahoriSemistableGaloisRep :=
  dslgsofp_holds (dSp_of (idealPowersAnnihilateCohomology_of_deepLevel hH (deepX_of_int hI)) hP) hA (goodOf_holds)
end WeightedShifting
end
