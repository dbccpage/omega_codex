import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
import Gln.Reciprocity.RegularWeight.NumberFields.CyclicTowers.GrunwaldWangStep
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.DefiniteGroupConstituents
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.BlockSumField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.FrattiniArgument
import Gln.Reciprocity.RegularWeight.NumberFields.Places.QuadraticExtensions

namespace DeRhamReciprocity
open AutomorphicTensorProduct.TensorProductFromCohomology

theorem liftingInputs_holds : AutomorphyLifting.E.SpectralCrystallineHypotheses := AutomorphyLifting.E.inp UnitaryTraceFormula.spec
theorem gal0E : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank := AutomorphyLifting.E.galoisRepresentationExistsEveryRank_holds liftingInputs_holds
theorem attachedRepInput_holds : AutomorphyLifting.E.At := AutomorphyLifting.E.at'
theorem kFl : PolarisedDeformation.K.Fl := fieldConstructions_unconditional
theorem kUp : PolarisedDeformation.K.Up := lifting_auxiliary_third_holds
theorem kLo : PolarisedDeformation.K.Lo := lifting_auxiliary_first_holds
theorem kKill : PolarisedDeformation.K.Kill := lifting_first_hypotheses_hold.kill
theorem iwPot : AutomorphyLifting.T.PotentiallyIwahoriLevel := AutomorphyLifting.potentiallyIwahoriLevel_holds

theorem w2S : StrongWeightChange :=
  W.strongWeightChange_holds gal0E UnitaryTraceFormula.Top.in1 UnitaryTraceFormula.seed' UnitaryTraceFormula.Top.up UnitaryTraceFormula.Top.down UnitaryTraceFormula.Top.upIrr UnitaryTraceFormula.Top.galDall TameTaylorWilesSystems.TaylorWilesLevels.splitDense
    _root_.TameTaylorWilesSystems.T.formsFreeBaseChange_holds AutomorphyLifting.E.T.out0_holds kFl kLo kUp kKill iwPot attachedRepInput_holds (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.psuIw unitaryCuspSmallCentres_holds global_property_holds)
    (_root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.principalSeriesOfType_of_segG_glob unitaryCuspSmallCentres_holds global_property_holds) _root_.TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.congruenceSubgroupTorsionFree_holds global_property_holds
theorem w2T : W2T := w2S.w2t

theorem frattini_avoidFieldKeepsJointImage_holds : FrattiniAvoidFieldKeepsJointImage := avoidFieldKeepsJointImage_of_frattiniAvoidField (RegularReciprocity.frattiniAvoidField_of RegularReciprocity.fGal RegularReciprocity.fAb)
theorem crBox : CrystallineOverP₂ := FramedDeformation.crBox_of FramedDeformation.CrystallineBox.crystallineAnyWeight₂
theorem liftX0 (h0 : FramedDeformation.T.PolarisedLiftingPotCrystalline) : AutomorphyLiftingStatement₂ potCrystallineLocalTheory True False := FramedDeformation.crystalline_lifting_of h0 frattini_avoidFieldKeepsJointImage_holds attachedRepInput_holds kUp kFl
end DeRhamReciprocity
