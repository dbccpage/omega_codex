import geometry.cylinder_covering.angular.Admissibility
import geometry.cylinder_covering.angular.Aperture
import geometry.cylinder_covering.angular.Cubic
import geometry.cylinder_covering.angular.CubicEstimates
import geometry.cylinder_covering.angular.EqualPartition
import geometry.cylinder_covering.angular.GeneralArea
import geometry.cylinder_covering.angular.GeneralCap
import geometry.cylinder_covering.beams.FullStatement
import geometry.cylinder_covering.beams.PositivePart
import geometry.cylinder_covering.beams.RectangleCylinder
import geometry.cylinder_covering.caps.CoverageBounds
import geometry.cylinder_covering.caps.FiniteCylinders
import geometry.cylinder_covering.convexity.CanonicalRegularSimilarity
import geometry.cylinder_covering.convexity.CompactParallelogramCover
import geometry.cylinder_covering.convexity.ConvexPerturbationInverse
import geometry.cylinder_covering.convexity.FiniteCauchyVariation
import geometry.cylinder_covering.convexity.FinitePlaneMeasure
import geometry.cylinder_covering.convexity.GeneralCapFamily
import geometry.cylinder_covering.convexity.GeneralCapScalarHelpers
import geometry.cylinder_covering.convexity.InverseSqrtBounds
import geometry.cylinder_covering.convexity.OpenThickening
import geometry.cylinder_covering.convexity.RegularSimilarityBasis
import geometry.cylinder_covering.convexity.SpectralNormComparison
import geometry.cylinder_covering.convexity.ThresholdInverse
import geometry.cylinder_covering.cubic.ScalarEstimates
import geometry.cylinder_covering.footprints.Limits
import geometry.cylinder_covering.nilpotent.ExplicitCorollaries
import geometry.cylinder_covering.nilpotent.ZeroProfile
import geometry.cylinder_covering.physical.HalfTilt
import geometry.cylinder_covering.physical.MinimumExamples
import geometry.cylinder_covering.radial.Alignment
import geometry.cylinder_covering.rational.Bundle
import geometry.cylinder_covering.rational.NormalizedCost
import geometry.cylinder_covering.rational.PotentialExamples
import geometry.cylinder_covering.rational.StrictInverse
import geometry.cylinder_covering.rational.UncenteredCoefficients
import geometry.cylinder_covering.Results
import geometry.cylinder_covering.simplex.ZeroShift

namespace OAI

namespace CylinderCovering

theorem fourPaperMain :
    AngularExplicitStatement ∧
    RuledApproximation.HyperbolicStatement ∧
    RuledApproximation.NilpotentC1Statement ∧
    RegularParallelogramCounterexampleStatement ∧
    RegularOpenCounterexampleStatement ∧
    RadialSweep.AlignedStatement ∧
    RadialSweep.ActualSweepStatement := by
  exact ⟨angularExplicit, ruledHistorical.1, nilpotentC1,
    regularParallelogramCounterexample, regularOpenCounterexample,
    radialAligned, radialActualSweep⟩

end CylinderCovering

end OAI
