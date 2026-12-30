import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PreliminaryField.CharacterKernelField
import Gln.Reciprocity.RegularWeight.Lattices.IntegralStructures.HighestWeightLattices
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.ProductLevels
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.HodgeTateWeightComparison
import Gln.Reciprocity.RegularWeight.GroupTheory.Characters.Division
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.EndpointStatements
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.BaseAndSteps
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.Endpoint
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.UltraproductPowers
import Gln.Reciprocity.RegularWeight.Families.Patching.PrimeUniqueness
import Gln.Reciprocity.RegularWeight.Families.Patching.TorsionFreeFiniteness
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.IntegralLocalization
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.Patching.AutomorphicSide
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightChains.Main
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepRing
import Gln.Reciprocity.RegularWeight.Families.GenericRoots.ClassicalWeightFiniteness
namespace ReciprocityAssembly
open ChangeOfWeight
structure WeightChangeLevel : Prop where
  fr : ReciprocityAssembly.A.FrPre
  rdy : T.ReadyEx
  ring : WeightChangeSteps.T.RingEx
  step : WeightChangeSteps.T.StepEx
  gal : T.GalOfB
  loc : WeightChangeSteps.T.LocInY
  seed : T.SeedOfB
  fin : T.EndOfB
theorem setY_of_weightChangeLevel (y : WeightChangeLevel) : T.WeightChangeSetupExists := T.setOfHolds y.rdy y.ring y.step y.gal (locOfB_of y.loc) y.seed y.fin
theorem coreY_of_weightChangeLevel (g : RegularReciprocity.W0.GaloisRepOfForms False) (y : WeightChangeLevel) : T.WeightChangeOverFinalField :=
  T.coreYOfHolds (setY_of_weightChangeLevel y) KillingAfterLocalization.seedGoodHolds primeUniqueness_holds T.weightChange_end_holds oneDegFHolds oneGlueHolds (oneGoodHolds eulHolds)
    classicalFibre_holds IntegralDuality.topC_holds NormFunctor.C.endG_holds₂ AutomorphicCohomology.a2o_holds (NormFunctor.C.galAeM g)
theorem changeOfWeight_of_weightChangeLevel (g : RegularReciprocity.W0.GaloisRepOfForms False) (y : WeightChangeLevel) : T.LiftingWithWeightChange :=
  NormFunctor.C.pTwoCM (FramedDeformation.galoisSetting_of_stepCongruent fun l _ => PeriodModule.rdyEx l) (coreY_of_weightChangeLevel g y) NormFunctor.C.lattice_over_common_field_exists NormFunctor.C.psiExM WeightedShifting.traceEqOfEqOffCharacterKernel_holds y.fr
end ReciprocityAssembly
