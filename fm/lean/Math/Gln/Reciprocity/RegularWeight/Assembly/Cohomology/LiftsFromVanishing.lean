import Gln.Reciprocity.RegularWeight.Assembly.Cohomology.ConditionalLifts
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.Polarisable.Main
namespace AutomorphicCohomology
theorem eigPi_holds : WeightedShifting.EigPi := eigPi_of IntegralDuality.baseCh_holds IntegralDuality.finTop_holds IntegralDuality.locP_holds
theorem eigPiJ_holds : EigPiJ := eigPiJ_of IntegralDuality.baseCh_holds IntegralDuality.finTop_holds
theorem lifts_of_van [IwahoriModel.Rank] (hV : UnitaryVanishing.Van) : TorsionCoefficientVanishingStatement ∧ LatticeCoefficientVanishingStatement ∧ LiftG ∧ LiftAnnihilatorForm ∧ CharacteristicZeroLift ∧ LiftCW :=
  ⟨torsionCoefficientVanishingStatement_of hV, latticeCoefficientVanishingStatement_of hV IntegralDuality.finTop_holds IntegralDuality.finPres_holds,
    lifts_of hV IntegralDuality.finTop_holds IntegralDuality.finPres_holds IntegralDuality.baseCh_holds UnitaryTraceFormula.Top.galW⟩
end AutomorphicCohomology
