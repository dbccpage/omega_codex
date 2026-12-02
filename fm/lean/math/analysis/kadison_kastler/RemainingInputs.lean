import analysis.kadison_kastler.UniversalStability
import analysis.kadison_kastler.TomiyamaField
import analysis.kadison_kastler.FiniteType
import analysis.kadison_kastler.RegularLocalizationReconstruction
import analysis.kadison_kastler.SpectralCommutant
import analysis.kadison_kastler.DiagonalDecomposition
import analysis.kadison_kastler.ProperInfiniteProjectionCopies
import analysis.kadison_kastler.VonNeumannSpectralCut
import analysis.kadison_kastler.TypeIIIProjectionComparison
import analysis.kadison_kastler.TwoRatioProductConstruction
import analysis.kadison_kastler.PointedPowerProduct
import analysis.kadison_kastler.KaplanskyDensity
import analysis.kadison_kastler.TypeIInjectivity
import analysis.kadison_kastler.InfiniteFactorProperInfiniteness
import analysis.kadison_kastler.CentralAveragingLimit
import analysis.kadison_kastler.ModularSpectralConstruction
import analysis.kadison_kastler.FactorialCoreSourceType
import analysis.kadison_kastler.HardyEvaluationConstruction
import analysis.kadison_kastler.CentralPairConstruction
import analysis.kadison_kastler.SimpleDerivationConstruction
import analysis.kadison_kastler.BoundaryConstruction
import analysis.kadison_kastler.MultiplicationCorrectionConstruction

namespace OAI

/-! # Conditional strong stability from expected matrix subfactors

Existence of an expected matrix subfactor implies universal strong stability.
The other hypotheses of the general stability criterion follow from the
constructed operator-algebraic results.
-/

namespace KadisonKastler

noncomputable section

universe u

/-- Existence of expected matrix subfactors in the absorbed type III₁ setting. -/
structure RemainingStabilityPublishedInputs : Prop where
  expected : PublishedExpectedMatrixSubfactor.{u}

/-- Expected matrix subfactors supply the hypotheses of the general stability criterion. -/
theorem RemainingStabilityPublishedInputs.toPublished
    (h : RemainingStabilityPublishedInputs.{u}) : UniversalStabilityPublishedInputs.{u} where
  finite := {
    boundary := publishedBoundary
    tomiyama := by
      intro H _ _ _ _ G D _ _ _ _ μ _
      exact publishedFieldTomiyama
    finiteType := fun H _ _ _ _ => publishedFiniteType }
  coreCommutant := publishedRegularCommutant
  realSpectral := publishedRealSpectralCommutant
  diagonal := publishedRealDiagonalDecomposition
  copies := publishedProperInfiniteProjectionCopies
  spectral := publishedVonNeumannSpectralCut
  comparison := publishedTypeIIIProjectionComparison
  sakai := publishedSimpleDerivationInner
  hardy := publishedHardyMultiplierEvaluation
  correction := fun H _ _ _ M => publishedMultiplicationCorrection M
  product := publishedTwoRatioProduct
  pointed := publishedPointedMatrixOperations
  modular := publishedModularSpectralResolution
  coreClassification := publishedFactorialModularCore
  kaplansky := publishedKaplanskyDensity
  expected := h.expected
  typeI := fun H _ _ _ _ => publishedTypeIInjectivity
  infiniteType := publishedInfiniteFactorProperlyInfinite
  central := publishedCentralPairDecomposition
  dixmier := fun H _ _ _ M => publishedDixmierAveraging M

/-- Expected matrix subfactors imply the universal stability statement.
Its tolerance precedes every representation. -/
theorem universal_strong_stability_of_remaining
    (h : RemainingStabilityPublishedInputs.{u}) : UniversalStrongStability.{u} :=
  universal_strong_stability_of_published h.toPublished

end

end KadisonKastler

end OAI
