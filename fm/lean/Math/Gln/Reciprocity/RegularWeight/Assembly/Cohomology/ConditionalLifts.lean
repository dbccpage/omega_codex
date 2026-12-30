import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.TorsionVanishing
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.GaloisPoint
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.OperatorSupport
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.PerfectPairingCharacterModule
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.CoherentRings
namespace AutomorphicCohomology
theorem shK_holds : ShK := shapiroImplication_holds IntegralDuality.elem IntegralDuality.mapLaw IntegralDuality.htp IntegralDuality.semi IntegralDuality.cmp
theorem eigPi_of (hB : IntegralDuality.BaseCh) (hF : IntegralDuality.FinTop) (hL : IntegralDuality.CohomologyInvertingP) : WeightedShifting.EigPi :=
  eigPiOf_holds a2i_holds cohIso_holds hB hF IntegralDuality.shP IntegralDuality.partGL IntegralDuality.generalLinear_geometricData IntegralDuality.pullS IntegralDuality.congruenceTorsionFree_holds₂ IntegralDuality.cohV IntegralDuality.psepV hL
theorem eigPiJ_of (hB : IntegralDuality.BaseCh) (hF : IntegralDuality.FinTop) : EigPiJ :=
  eigPiJOf_holds a2i_holds cohIso_holds hB hF IntegralDuality.shP IntegralDuality.partGL IntegralDuality.generalLinear_geometricData IntegralDuality.pullS IntegralDuality.congruenceTorsionFree_holds₂ IntegralDuality.cohV
variable [IwahoriModel.Rank]
theorem torsionCoefficientVanishingStatement_of (hV : UnitaryVanishing.Van) : TorsionCoefficientVanishingStatement :=
  vanTOf_holds hV IntegralDuality.vanH IntegralDuality.compactSupportVanishingAboveMiddle_holds IntegralDuality.shP IntegralDuality.unitarySPartExists_holds IntegralDuality.unitary_geometricData IntegralDuality.pullS IwahoriModel.VC.localUnitaryEmbedding_exists
theorem latticeCoefficientVanishingStatement_of (hV : UnitaryVanishing.Van) (hF : IntegralDuality.FinTop) (hP : IntegralDuality.FinPres) : LatticeCoefficientVanishingStatement :=
  vanOOf_holds (torsionCoefficientVanishingStatement_of hV) (IntegralDuality.vanP_of hF hP IntegralDuality.coefficientLongExactSequence_holds) (IntegralDuality.vanQ_of hF hP) IntegralDuality.cohV IntegralDuality.psepV IntegralDuality.unitarySPartExists_holds IntegralDuality.unitary_geometricData IntegralDuality.pullS
theorem lifts_of (hV : UnitaryVanishing.Van) (hF : IntegralDuality.FinTop) (hP : IntegralDuality.FinPres) (hB : IntegralDuality.BaseCh) (hG : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) :
    LiftG ∧ LiftAnnihilatorForm ∧ CharacteristicZeroLift ∧ LiftCW :=
  have o := latticeCoefficientVanishingStatement_of hV hF hP
  have g := liftGOf_holds o chrS_holds hB IntegralDuality.shP IntegralDuality.unitarySPartExists_holds IntegralDuality.unitary_geometricData IntegralDuality.pullS IwahoriModel.VC.localUnitaryEmbedding_exists cohIso_holds
  ⟨g, liftAOf_holds o chrS_holds hB IntegralDuality.shP IntegralDuality.unitarySPartExists_holds IntegralDuality.unitary_geometricData IntegralDuality.pullS IwahoriModel.VC.localUnitaryEmbedding_exists cohIso_holds,
    liftCOf_holds o g hG IntegralDuality.unitarySPartExists_holds IwahoriModel.VC.localUnitaryEmbedding_exists, liftCWOf_holds o g hG IntegralDuality.unitarySPartExists_holds IwahoriModel.VC.localUnitaryEmbedding_exists⟩
end AutomorphicCohomology
