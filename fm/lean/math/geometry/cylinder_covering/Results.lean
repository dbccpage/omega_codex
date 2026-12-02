import geometry.cylinder_covering.ruled.MotionJacobian
import geometry.cylinder_covering.ruled.BoundaryCertificates
import geometry.cylinder_covering.angular.ZeroTilt
import geometry.cylinder_covering.rational.InverseSum
import geometry.cylinder_covering.ruled.Jacobian
import geometry.cylinder_covering.physical.CapMarginThreshold
import geometry.cylinder_covering.singular.Hessian
import geometry.cylinder_covering.rational.Potential
import geometry.cylinder_covering.caps.FractionalEstimates
import geometry.cylinder_covering.convexity.LevelCrossing
import geometry.cylinder_covering.radial.EqualityCover
import geometry.cylinder_covering.nilpotent.Profile
import geometry.cylinder_covering.simplex.OverlapVolume
import geometry.cylinder_covering.nilpotent.Corollaries
import geometry.cylinder_covering.singular.Stream
import geometry.cylinder_covering.singular.OverlapRemainder
import geometry.cylinder_covering.ruled.EigenframeGeometry
import geometry.cylinder_covering.nilpotent.ApexIdentities
import geometry.cylinder_covering.angular.Construction
import geometry.cylinder_covering.cubic.Profile
import geometry.cylinder_covering.angular.CubicRescaled
import geometry.cylinder_covering.barycentric.ProjectionFactor
import geometry.cylinder_covering.rational.RationalThresholdSource
import geometry.cylinder_covering.convexity.ResidualDisk
import geometry.cylinder_covering.ruled.WeightedCost
import geometry.cylinder_covering.angular.CartesianSelectedCover
import geometry.cylinder_covering.physical.Support
import geometry.cylinder_covering.radial.Regularity
import geometry.cylinder_covering.radial.OverlapQuantitative
import geometry.cylinder_covering.convexity.OrthonormalHeightComparison
import geometry.cylinder_covering.caps.TrapezoidGeometry
import geometry.cylinder_covering.nilpotent.ExceptionalSupport
import geometry.cylinder_covering.ruled.Local
import geometry.cylinder_covering.nilpotent.RateCertificates
import geometry.cylinder_covering.barycentric.Enclosure
import geometry.cylinder_covering.convexity.ConvexBodyShadowBounds
import geometry.cylinder_covering.convexity.ProjectionShapeSupport
import geometry.cylinder_covering.beams.ShapeEquivalence
import geometry.cylinder_covering.angular.TableConsequences
import geometry.cylinder_covering.physical.PaddedFinite
import geometry.cylinder_covering.beams.ProjectionFactor
import geometry.cylinder_covering.rational.OpenSchedules
import geometry.cylinder_covering.convexity.RegularOpenParallelogram
import geometry.cylinder_covering.rational.GlobalDifferential
import geometry.cylinder_covering.rational.GlobalTopology
import geometry.cylinder_covering.angular.DirectBounds
import geometry.cylinder_covering.beams.NeighborhoodSimilarity
import geometry.cylinder_covering.angular.CartesianObstruction
import geometry.cylinder_covering.angular.CartesianRemainder
import geometry.cylinder_covering.radial.ZeroCapSeparation
import geometry.cylinder_covering.physical.CostVariants
import geometry.cylinder_covering.physical.Triangles
import geometry.cylinder_covering.physical.Minimum
import geometry.cylinder_covering.physical.CapNormalized
import geometry.cylinder_covering.angular.SquaredDirect
import geometry.cylinder_covering.radial.UniformApproximation
import geometry.cylinder_covering.radial.Variants
import geometry.cylinder_covering.footprints.Polygon
import geometry.cylinder_covering.rational.EqualityCover
import geometry.cylinder_covering.radial.UniformTags
import geometry.cylinder_covering.footprints.Finite
import geometry.cylinder_covering.caps.Certificates
import geometry.cylinder_covering.physical.CapFinite
import geometry.cylinder_covering.caps.FiniteTheorem
import geometry.cylinder_covering.caps.FiniteShape
import geometry.cylinder_covering.caps.Geometry
import geometry.cylinder_covering.physical.FootprintRate
import geometry.cylinder_covering.rational.Equality
import geometry.cylinder_covering.footprints.QuadraticPhysicalFootprints
import geometry.cylinder_covering.beams.NeighborhoodCovers
import geometry.cylinder_covering.beams.Full
import geometry.cylinder_covering.beams.NeighborhoodFinite
import geometry.cylinder_covering.ruled.LocalEndpoint
import geometry.cylinder_covering.rational.GlobalInversion
import geometry.cylinder_covering.rational.DictionaryFull
import geometry.cylinder_covering.beams.Core
import geometry.cylinder_covering.physical.Finite
import geometry.cylinder_covering.radial.VariantsCore
import geometry.cylinder_covering.footprints.PhysicalConvergence
import geometry.cylinder_covering.angular.Extensions
import geometry.cylinder_covering.singular.Extensions
import geometry.cylinder_covering.physical.Coverage
import geometry.cylinder_covering.rational.DictionaryExpansion
import geometry.cylinder_covering.radial.SqrtActual
import geometry.cylinder_covering.nilpotent.Theorem
import geometry.cylinder_covering.singular.EdgeOneResults
import geometry.cylinder_covering.barycentric.Core
import geometry.cylinder_covering.footprints.Certificates
import geometry.cylinder_covering.convexity.RegularAngularDefinitions
import geometry.cylinder_covering.rational.Construction
import geometry.cylinder_covering.angular.GeneralTheorem
import geometry.cylinder_covering.convexity.RegularBaseVariants
import geometry.cylinder_covering.convexity.OpenParallelogram
import geometry.cylinder_covering.singular.Endpoint
import geometry.cylinder_covering.cartesian.Full
import geometry.cylinder_covering.ruled.Comparison
import geometry.cylinder_covering.rational.RationalThreshold
import geometry.cylinder_covering.ruled.ZeroDiagonal
import geometry.cylinder_covering.nilpotent.Cost
import geometry.cylinder_covering.barycentric.Metric
import geometry.cylinder_covering.nilpotent.SmoothRateTheorem
import geometry.triangular_covering.Main
import geometry.ruled_covering.Main
import geometry.cylinder_covering.nilpotent.C1
import geometry.cylinder_covering.ruled.C1Definitions
import geometry.cylinder_covering.convexity.GlobalDefinitions
import geometry.cylinder_covering.angular.SharpArea
import geometry.cylinder_covering.ruled.Projection
import geometry.cylinder_covering.angular.CubicTheorem
import geometry.cylinder_covering.angular.CubicMain
import geometry.cylinder_covering.cubic.Contraction
import geometry.cylinder_covering.cubic.ScaledLaws
import geometry.cylinder_covering.radial.Assembly
import geometry.cylinder_covering.radial.ActualEndpoint
import geometry.cylinder_covering.convexity.RegularCounterexamples
import geometry.cylinder_covering.angular.EndpointScaled
import geometry.cylinder_covering.simplex.ProjectionIdentity

namespace OAI

namespace CylinderCovering

theorem triangularHistorical :
    TriangularCovering.A_min = TriangularCovering.H ∧
      TriangularCovering.MainAsymptotic ∧ TriangularCovering.NormalizedCounterexample :=
  TriangularCovering.main

theorem ruledHistorical : RuledApproximation.FullMain :=
  RuledApproximation.fullMain

theorem nilpotentC1 : RuledApproximation.NilpotentC1Statement :=
  RuledApproximation.nilpotentC1

theorem angularExplicit : AngularExplicitStatement :=
  ⟨TriangularCovering.angularArea_result, TriangularCovering.explicitAngular_result⟩

theorem ruledProjection : RuledApproximation.PhysicalProjectionStatement :=
  RuledApproximation.physicalProjection_proof

theorem angularCubic : Cubic.FullCubicStatement := Cubic.fullCubic_proof

theorem radialAligned : RadialSweep.AlignedStatement := RadialSweep.aligned_radial_sweep

theorem radialActualSweep : RadialSweep.ActualSweepStatement :=
  RadialSweep.actual_radial_sweep

theorem regularTriangularCounterexample : RegularTriangularCounterexampleStatement :=
  regularTriangularCounterexample_result

theorem simplexProjectionIdentity : SimplexProjectionIdentityStatement :=
  simplexProjectionIdentity_result

theorem angularEndpoint : AngularEndpointStatement := AngularEndpoint.endpoint_cover

theorem angularEndpointScaled : AngularEndpointScaledStatement :=
  AngularEndpoint.endpoint_scaled_cover

theorem Cubic.scaledMain : Cubic.ScaledMainStatement ∧ Cubic.RescaledFiniteCoverStatement :=
  ⟨Cubic.scaledMain_proof, Cubic.rescaledFiniteCover_proof⟩

theorem regularParallelogramCounterexample : RegularParallelogramCounterexampleStatement :=
  regularParallelogramCounterexample_result

theorem regularOpenCounterexample : RegularOpenCounterexampleStatement :=
  regularOpenCounterexample_result

theorem openParallelogramEnlargement :
    ∀ {n : ℕ} (C : Fin n → RuledApproximation.Cylinder),
      (∀ i, (C i).parallelogram) → ∀ {ε : ℝ}, 0 < ε →
      ∃ D : Fin n → RuledApproximation.Cylinder,
        (∀ i, (D i).axis = (C i).axis) ∧
        (∀ i, (D i).openParallelogram ∧ (D i).openBounded) ∧
        RuledApproximation.familySet C ⊆ RuledApproximation.familySet D ∧
        RuledApproximation.familyArea D < RuledApproximation.familyArea C + ε :=
  by
    intro n C hC ε hε
    exact RuledApproximation.finite_enlarge_openParallelogram (n := n) C hC (ε := ε) hε

theorem singularFlexible : FlexibleSingular.Statement := FlexibleSingular.flexible_singular

theorem cartesianAperture : CartesianFullStatement := CartesianCaps.cartesian_full

theorem ruledComparisons :
    RuledApproximation.SpectralNormComparisonStatement ∧
    RuledApproximation.PhysicalScalingInvarianceStatement ∧
    RuledApproximation.PhysicalNormChangeStatement :=
  ⟨RuledApproximation.spectralNormComparison_proof,
    RuledApproximation.physicalScalingInvariance_proof,
    RuledApproximation.physicalNormChange_proof⟩

theorem rationalThreshold : SlopeRational.ThresholdInclusionStatement :=
  SlopeRational.thresholdInclusion_main

theorem orthogonalZeroDiagonal : RuledApproximation.OrthogonalZeroDiagonalStatement :=
  RuledApproximation.orthogonalZeroDiagonal_proof

theorem nilpotentSaving : Nilpotent.CostSavingStatement := Nilpotent.costSaving_result

theorem barycentricProjection : CylinderBarycentricMetric.ProjectionStatement :=
  CylinderBarycentricMetric.projectionStatement

theorem radialSquareRootCap : RadialSqrtCap.CompleteStatement :=
  RadialSqrtCap.complete_square_root_cap

theorem regularMetricNormalization : RegularMetricNormalizationStatement :=
  regularMetricNormalization_result
theorem angularGeneral : AngularGeneral.Statement := AngularGeneral.general_cap

theorem rationalConstruction : SlopeRational.ConstructionStatement :=
  SlopeRational.construction_main

theorem nilpotentConstruction : Nilpotent.FullConstructionStatement := Nilpotent.fullConstruction

theorem singularEdgeOneDictionary : SingularEdgeOne.DictionaryStatement := SingularEdgeOne.dictionary

theorem barycentricCore : BarycentricCoreStatement := RadialCoordinates.barycentricCore

theorem localFootprintCertificates : Footprints.LocalFootprintCertificates := Footprints.localFootprintCertificates

theorem regularAngularExplicit : RegularExplicitAngularStatement :=
  fun K hK ε hε hsmall => regular_explicit_angular (K := K) (ε := ε) hK hε hsmall

end CylinderCovering

namespace CylinderCovering

theorem rationalDictionaryCoefficients : RationalDictionary.CoefficientLimitsStatement := RationalDictionary.coefficient_limits

theorem rationalDictionaryExpansion : RationalDictionary.UncenteredExpansionStatement := RationalDictionary.uncentered_expansion

end CylinderCovering

namespace CylinderCovering

theorem singularExtensions : SingularExtensionsStatement := singularExtensions_proof

theorem unitEdgeTriangular : UnitEdgeFootprints.FullStatement :=
  UnitEdgeFootprints.full_unit_edge

end CylinderCovering

namespace CylinderCovering

theorem angularExtensions : AngularExtensions.Statement := AngularExtensions.full_extensions

end CylinderCovering

namespace CylinderCovering
theorem nilpotentSmoothRate : NilpotentRate.SmoothRateStatement := NilpotentRate.smoothRate
end CylinderCovering

namespace CylinderCovering

theorem shortenedBeamCosts : BeamCost.CostStatement := BeamCost.fullCost

theorem rationalGlobalInversion : SlopeRational.GlobalWedgeInversionStatement := SlopeRational.globalWedgeInversion_main

theorem ruledProductLocal : ProductLocal.CompleteLocalStatement := ProductLocal.complete_local_proof

theorem ruledProductCellGeometry : ProductCells.GeometryStatement := ProductCells.geometry_proof

theorem rationalDictionary : RationalDictionary.GeometryAndRealizationsStatement :=
  RationalDictionary.geometry_and_realizations

end CylinderCovering

namespace CylinderCovering

theorem beamNeighborhoodAlternative : BeamNeighborhoodRealization.AlternativeStatement :=
  BeamNeighborhoodRealization.alternativeStatement

theorem shortenedBeams : ShortenedBeam.FullStatement := ShortenedBeam.fullConstruction

theorem beamNeighborhoodCounterexamples :
    ShortenedBeam.NeighborhoodMixedStatement ∧ ShortenedBeam.NeighborhoodStrictStatement :=
  ⟨ShortenedBeam.neighborhoodMixedStatement, ShortenedBeam.neighborhoodStrictStatement⟩

end CylinderCovering

namespace CylinderCovering

theorem rationalEquality : SlopeRational.EqualityConfigurationStatement := SlopeRational.equalityConfiguration_main

theorem physicalFootprintCertificates : Footprints.PhysicalFootprintCertificates ∧ PhysicalFootprints.ProjectionShapeStatement := ⟨Footprints.physicalFootprintCertificates, PhysicalFootprints.projection_shapes⟩

end CylinderCovering

namespace CylinderCovering

theorem canonicalFootprintFinite : CanonicalFootprintFinite.Statement := CanonicalFootprintFinite.canonical_footprint_finite

theorem halfheightCertificates : HalfheightCertificates.Statement := HalfheightCertificates.main

theorem physicalCapFinite : RadialPhysical.PhysicalCapCoverageStatement ∧ RadialPhysical.PhysicalCapFiniteStatement := ⟨RadialPhysical.physical_cap_coverage, RadialPhysical.physical_cap_finite⟩

end CylinderCovering

namespace CylinderCovering

theorem absoluteFootprintPolygon : Footprints.AbsolutePolygonStatement := Footprints.absolute_polygon_statement

theorem rationalEqualityCover : SlopeRational.EqualityCover.Statement := SlopeRational.EqualityCover.equality_cover

theorem radialVariants : RadialVariantsStatement := radialVariants_proof

end CylinderCovering

namespace CylinderCovering

theorem physicalCoordinateCosts : RadialPhysical.PhysicalCostVariantsStatement := RadialPhysical.physical_cost_variants

theorem physicalTriangleConstruction : RadialPhysical.ExplicitTriangles.ConstructionStatement := RadialPhysical.ExplicitTriangles.physical_triangle_construction

theorem physicalNormalization : RadialPhysical.PhysicalMinimum.Statement := RadialPhysical.PhysicalMinimum.physical_minimum

theorem physicalCapNormalized : RadialPhysical.PhysicalCapNormalizedStatement := RadialPhysical.physical_cap_normalized

theorem angularSquaredDirect : AngularEstimates.SquaredDirectStatement := AngularEstimates.uniform_squared_direct

theorem radialUniformApproximation : RadialUniformApproximation.Statement := RadialUniformApproximation.uniform_approximation

end CylinderCovering

namespace CylinderCovering
theorem regularBeamNeighborhood : ShortenedBeam.RegularNeighborhoodStatement := ShortenedBeam.regularNeighborhoodStatement
end CylinderCovering

namespace CylinderCovering
theorem rationalOpenSchedules : SlopeRational.OpenPaddingSchedulesStatement := SlopeRational.openPaddingSchedules_main

theorem regularOpenParallelogram : ∀ K : Set Space, IsRegularTetrahedron K → ∃ n : ℕ, ∃ C : Fin n → RuledApproximation.Cylinder, (∀ i, (C i).openParallelogram ∧ (C i).openBounded) ∧ K ⊆ RuledApproximation.familySet C ∧ RuledApproximation.familyArea C < minimumShadowArea K / 2 ∧ relativeCost K C < 1 / 2 := regularOpenParallelogramCounterexample_result
end CylinderCovering

namespace CylinderCovering
theorem physicalPaddedFinite : RadialPhysical.PhysicalPaddedFiniteStatement := RadialPhysical.physical_padded_finite

theorem beamProjectionFactor : ShortenedBeam.ProjectionFactor.Statement := ShortenedBeam.ProjectionFactor.statement
end CylinderCovering

namespace CylinderCovering
theorem barycentricEnclosure : RadialCoordinates.BarycentricSector.EnclosureStatement :=
  RadialCoordinates.BarycentricSector.enclosureStatement
end CylinderCovering

namespace CylinderCovering
theorem nilpotentSmoothRateCertificates : NilpotentRate.CompleteSmoothRateStatement :=
  NilpotentRate.completeSmoothRate
end CylinderCovering

namespace CylinderCovering
theorem radialOverlapQuantitative : RadialOverlapQuantitative.Statement := RadialOverlapQuantitative.quantitative_overlap

theorem orthonormalHeightCoverage : OrthonormalHeight.CoverageStatement := OrthonormalHeight.cubic_coverage

theorem halfheightGeometry : HalfheightFinite.GeometryStatement := HalfheightFinite.full_halfheight_geometry

end CylinderCovering

end OAI
