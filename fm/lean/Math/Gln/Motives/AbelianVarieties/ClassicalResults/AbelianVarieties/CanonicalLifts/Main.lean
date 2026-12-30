import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamily.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.IntegralTranslations
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.PolarisedIsometry
import Gln.Motives.AbelianVarieties.ClassicalResults.Heights.CanonicalThetaHeight.Slices
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.AppellHumbert.WeilPairingTheorems
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.CMType
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.DeligneModuleTorus
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.DyeTheorem
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.CountableOrbit
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.HeisenbergIrreducible
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.LagrangeResolvents
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.PotentiallyUnramified
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.InertiaField
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.FixedSemicharacter
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.FrameChange
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.TorsionPoints
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.HeisenbergGroup
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.ChangeOfOriginFrame
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.AlgebraicModel
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.PotentiallyUnramified02
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.IntegralMatrices
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.DescentDatumMatrix
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.Descent
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.TorsionCount
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.NeronOggShafarevich
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.CubeRootLineBundle
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.PolarisationTypeSpecialisation
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.FrameOverLocalRing
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.IsomorphismChangeOfFrame
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.CanonicalLifts.GoodReductionInFamily

namespace AbelianMotives.ClassicalResults₂.CanonicalLifts₂

theorem pre_holds : DeligneModuleMemberExistence := fPre aTorus dyeFixedQuadraticForm_holds
theorem heis_holds : SymmetricBundleHeisenbergGroup := fHeis fCalc fMoves AppellHumbert₂.stCount
theorem descend_holds : FDescend := fDescend VersalFamily.val VersalFamily.aut fCalc heis_holds pre_holds (fIntegral fCalc heis_holds fMoves aOrbit)
  (fStep fCalc heis_holds fConverse pre_holds) aSpan aResolvent

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem unram_holds : FUnram ℓ := fUnram ℓ (ComplexMultiplication.open_holds ℓ) (aTame ℓ)
theorem goodRed_holds : HGoodRed ℓ := hGoodRed ℓ aInertia (neronOggShafarevichCriterion_of_count sCount) (sExtend sRoot) sFrame (sIso ℓ)

theorem lift_holds : CanonicalLiftExistence ℓ :=
  hLift_of ℓ aType SiegelFamily.frames_holds SiegelFamily.principal_torus_mem_family CanonicalThetaHeight.sLin CanonicalThetaHeight.sSlices (fSlide CanonicalThetaHeight.lMoved) pre_holds
    (fAlgebraic heis_holds fConverse pre_holds aSpan aOrbit ComplexMultiplication.aType) (unram_holds ℓ) descend_holds (goodRed_holds ℓ)
    (ComplexMultiplication.transport_holds ℓ) (ComplexMultiplication.conj_holds ℓ) (ComplexMultiplication.frobLift_holds ℓ) (ComplexMultiplication.conjugate_holds ℓ)

end AbelianMotives.ClassicalResults₂.CanonicalLifts₂
