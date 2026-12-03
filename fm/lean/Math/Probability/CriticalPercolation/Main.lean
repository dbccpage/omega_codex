import Mathlib
import Probability.CriticalPercolation.GraphGeometry.ObjectKernel
import Probability.CriticalPercolation.Clusters.ClusterObjectAvoidanceCross
import Probability.CriticalPercolation.Clusters.ThreeClusterAvoidanceSecond
import Probability.CriticalPercolation.GraphGeometry.ResidualConvertedVariance
import Probability.CriticalPercolation.Clusters.ThreeClusterAvoidanceGeneral
import Probability.CriticalPercolation.GraphGeometry.ProbIsolateThree
import Probability.CriticalPercolation.GraphGeometry.PhaseStepCharge
import Probability.CriticalPercolation.GraphGeometry.EraseBond
import Probability.CriticalPercolation.GraphGeometry.OpenGraphInsert
import Probability.CriticalPercolation.GraphGeometry.CutEdges
import Probability.CriticalPercolation.GraphGeometry.CutEdgesSubsetIncident
import Probability.CriticalPercolation.Gluing.ContactPivot
import Probability.CriticalPercolation.Exploration.ReachableIncidenceImp
import Probability.CriticalPercolation.Gluing.ContactExitPivot
import Probability.CriticalPercolation.Exploration.TranscriptWeight
import Probability.CriticalPercolation.GraphGeometry.UpdateKernel
import Probability.CriticalPercolation.GraphGeometry.ExpectedResidualAlt
import Probability.CriticalPercolation.GraphGeometry.ColumnHitOthersOffdiag
import Probability.CriticalPercolation.GraphGeometry.LastInverseDiagonal
import Probability.CriticalPercolation.GraphGeometry.HittingSubAvoidance
import Probability.CriticalPercolation.Gluing.FiniteJointGluingStrict
import Probability.CriticalPercolation.Gluing.FiniteJointGluing
import Probability.CriticalPercolation.GraphGeometry.RestrictVertices
import Probability.CriticalPercolation.Modular.FiniteClusterTransport
import Probability.CriticalPercolation.Criticality.FiniteSeedTree
import Probability.CriticalPercolation.Gluing.CollarDistance
import Probability.CriticalPercolation.Gluing.InwardTrial
import Probability.CriticalPercolation.Gluing.LevelContactGeometry
import Probability.CriticalPercolation.Gluing.StoredPrediction
import Probability.CriticalPercolation.Criticality.ActualGrowth
import Probability.CriticalPercolation.GraphGeometry.MarkConnectivity
import Probability.CriticalPercolation.Criticality.GrowthEstimate
import Probability.CriticalPercolation.Gluing.SourceRelaySeparation
import Probability.CriticalPercolation.Gluing.FewContacts
import Probability.CriticalPercolation.Gluing.ContactSelection
import Probability.CriticalPercolation.Gluing.FreshContactTransfer
import Probability.CriticalPercolation.Gluing.DistanceCollarTransfer
import Probability.CriticalPercolation.Gluing.SourceLift
import Probability.CriticalPercolation.Gluing.SourceCollarTransfer
import Probability.CriticalPercolation.Gluing.FreshCollarExact
import Probability.CriticalPercolation.Gluing.FreshCorridor
import Probability.CriticalPercolation.Gluing.SourceConnectivity
import Probability.CriticalPercolation.ProductMeasure.SourceEventLaw
import Probability.CriticalPercolation.Gluing.ProspectiveCorridor
import Probability.CriticalPercolation.Gluing.RootCorridor
import Probability.CriticalPercolation.ProductMeasure.SourceMissLaw
import Probability.CriticalPercolation.Gluing.CoordinateProspective
import Probability.CriticalPercolation.Gluing.ApproximateMoveEndgame
import Probability.CriticalPercolation.Gluing.MoveWitness
import Probability.CriticalPercolation.Modular.MoveTransport
import Probability.CriticalPercolation.Exploration.IncidenceDegree
import Probability.CriticalPercolation.GraphGeometry.FiniteAdjacent
import Probability.CriticalPercolation.ProductMeasure.FiniteAdjacentMeasure
import Probability.CriticalPercolation.GraphGeometry.InfiniteAdjacent
import Probability.CriticalPercolation.Clusters.PercolationTail
import Probability.CriticalPercolation.Clusters.InfiniteUniqueness
import Probability.CriticalPercolation.Criticality.DirectionalTail
import Probability.CriticalPercolation.Gluing.StripMoves
import Probability.CriticalPercolation.GraphGeometry.StripContinuity
import Probability.CriticalPercolation.GraphGeometry.StripUniform
import Probability.CriticalPercolation.Criticality.FiniteSusceptibility
import Probability.CriticalPercolation.ProductMeasure.SusceptibilityMeasure
import Probability.CriticalPercolation.Criticality.PositiveCritical
import Probability.CriticalPercolation.GraphGeometry.StripCritical
import Probability.CriticalPercolation.GraphGeometry.EllipseSeed
import Probability.CriticalPercolation.GraphGeometry.StripCompactness
import Probability.CriticalPercolation.ProductMeasure.EllipseProbability
import Probability.CriticalPercolation.GraphGeometry.EllipseOrigin
import Probability.CriticalPercolation.GraphGeometry.EllipseUniform
import Probability.CriticalPercolation.GraphGeometry.CriticalCoordinates
import Probability.CriticalPercolation.Criticality.OneDimensionalCritical
import Probability.CriticalPercolation.GraphGeometry.GraphAction
import Probability.CriticalPercolation.GraphGeometry.ActionCoordinates
import Probability.CriticalPercolation.GraphGeometry.InducedCritical
import Probability.CriticalPercolation.Criticality.ComponentCritical
import Probability.CriticalPercolation.Nilpotent.AbelianDescent
import Probability.CriticalPercolation.Nilpotent.FiniteCyclicInheritance
import Probability.CriticalPercolation.GraphGeometry.OrbitQuotientTransfer
import Probability.CriticalPercolation.Nilpotent.StructuredVirtuallyNilpotent
import Probability.CriticalPercolation.Criticality.RestrictedInterpolation
import Probability.CriticalPercolation.Criticality.InfiniteInterpolation
import Probability.CriticalPercolation.Criticality.MinimalPair
import Probability.CriticalPercolation.Criticality.MinimalInterpolation
import Probability.CriticalPercolation.GraphGeometry.AdjacentLog
import Probability.CriticalPercolation.Criticality.InfiniteNearbyPair
import Probability.CriticalPercolation.Growth.SuperpolynomialContradiction
import Probability.CriticalPercolation.Growth.SuperpolynomialMain
import Probability.CriticalPercolation.GraphGeometry.OrbitalPower
import Probability.CriticalPercolation.GraphGeometry.OrbitalAction
import Probability.CriticalPercolation.Exploration.FrontierDivergence
import Probability.CriticalPercolation.Exploration.OpenFrontierDivergence
import Probability.CriticalPercolation.Gluing.UniformFreshBoundary
import Probability.CriticalPercolation.Modular.ModularGrowth
import Probability.CriticalPercolation.Criticality.ParameterLeftBounds
import Probability.CriticalPercolation.GraphGeometry.BallCutGeometry
import Probability.CriticalPercolation.Criticality.SparseLinearCritical
import Probability.CriticalPercolation.Criticality.MainResidualBoundary
import Probability.CriticalPercolation.Modular.ModularIncidence
import Probability.CriticalPercolation.Modular.WeightedQueryBand
import Probability.CriticalPercolation.Modular.TiltedMassTransport
import Probability.CriticalPercolation.Modular.PeakClusters
import Probability.CriticalPercolation.Modular.WeightedExplorationCost
import Probability.CriticalPercolation.Modular.WeightedDiscrepancyLimit
import Probability.CriticalPercolation.Modular.ModularSuperlevels
import Probability.CriticalPercolation.Modular.HeavyPeaks
import Probability.CriticalPercolation.Modular.WeightedPeakBand
import Probability.CriticalPercolation.Modular.GeometricPeakBand
import Probability.CriticalPercolation.Modular.HeavyThinning
import Probability.CriticalPercolation.Modular.HeavyDiscrepancy
import Probability.CriticalPercolation.Modular.SignedIncidenceTransport
import Probability.CriticalPercolation.Modular.ExpectedIncidenceTransport
import Probability.CriticalPercolation.Criticality.SignedCountIdentity
import Probability.CriticalPercolation.Criticality.AutDisplacement
import Probability.CriticalPercolation.Clusters.GraphErgodicity
import Probability.CriticalPercolation.Modular.HeavyClusterNumber
import Probability.CriticalPercolation.Modular.CriticalHeavyIdentity
import Probability.CriticalPercolation.Clusters.ForcedDisconnectContinuity
import Probability.CriticalPercolation.Modular.CriticalHeavyDrop
import Probability.CriticalPercolation.Modular.HeavyFiniteGeometry
import Probability.CriticalPercolation.Modular.CriticalHeavyUniqueness
import Probability.CriticalPercolation.Modular.MainLightBoundary
import Probability.CriticalPercolation.Criticality.InvariantFiniteSets
import Probability.CriticalPercolation.Modular.MainInfiniteLightBoundary
import Probability.CriticalPercolation.Modular.HeavyHarris
import Probability.CriticalPercolation.Modular.CriticalHeavyNull
import Probability.CriticalPercolation.Modular.LightTwoPointDecay
import Probability.CriticalPercolation.Clusters.CriticalClusterMultiplicity
import Probability.CriticalPercolation.GraphGeometry.EncounterGeometry
import Probability.CriticalPercolation.Modular.MainAllLightBoundary
import Probability.CriticalPercolation.Modular.LightCeiling
import Probability.CriticalPercolation.Criticality.UniformDescendingFan
import Probability.CriticalPercolation.Criticality.LocalDescendingBlock
import Probability.CriticalPercolation.Criticality.IntrinsicCriticalFragility
import Probability.CriticalPercolation.Criticality.DomainPercolation
import Probability.CriticalPercolation.Modular.LightSliceFrontier
import Probability.CriticalPercolation.Gluing.FreshExitContinuity
import Probability.CriticalPercolation.Gluing.DomainFreshExit
import Probability.CriticalPercolation.GraphGeometry.NestedLayerGeometry
import Probability.CriticalPercolation.Criticality.BlockLocalization
import Probability.CriticalPercolation.Criticality.UniformLocalContinuity
import Probability.CriticalPercolation.Criticality.LayerLocality
import Probability.CriticalPercolation.Exploration.LayerExposure
import Probability.CriticalPercolation.Criticality.LayerCounting
import Probability.CriticalPercolation.ProductMeasure.LayerExpectation
import Probability.CriticalPercolation.Criticality.LayerContradiction
import Probability.CriticalPercolation.Criticality.MainSparseBoundary
import Probability.CriticalPercolation.GraphGeometry.OrbitalPacking
import Probability.CriticalPercolation.GraphGeometry.OrbitalFiniteGeneration
import Probability.CriticalPercolation.GraphGeometry.RestrictedOrbitalPacking
import Probability.CriticalPercolation.Modular.ModularLevelGeometry
import Probability.CriticalPercolation.Classification.ConcreteStructureAssembly
import Probability.CriticalPercolation.Classification.FaithfulOrbitalModel
import Probability.CriticalPercolation.GraphGeometry.OrbitalStructureTransfer
import Probability.CriticalPercolation.GraphGeometry.FullOrbitalStructureTransfer
import Probability.CriticalPercolation.Growth.HomogeneousAverage
import Probability.CriticalPercolation.Growth.HomogeneousGrowth
import Probability.CriticalPercolation.Harmonic.PolynomialHarmonicSpace
import Probability.CriticalPercolation.Harmonic.CoverPoincare
import Probability.CriticalPercolation.Harmonic.HarmonicDimensionBound
import Probability.CriticalPercolation.Harmonic.LazyWalkProbability
import Probability.CriticalPercolation.Harmonic.WalkEnergyLower
import Probability.CriticalPercolation.Harmonic.WalkAlmostHarmonic
import Probability.CriticalPercolation.Harmonic.ProjectedWalkFunctions
import Probability.CriticalPercolation.Harmonic.AlmostHarmonicCompactness
import Probability.CriticalPercolation.Criticality.VirtualIndicability
import Probability.CriticalPercolation.LinearGroups.SolvableSparseClassification
import Probability.CriticalPercolation.Harmonic.HomogeneousCaccioppoli
import Probability.CriticalPercolation.Growth.HomogeneousPolynomialSpace
import Probability.CriticalPercolation.Growth.HomogeneousBallPacking
import Probability.CriticalPercolation.Harmonic.HomogeneousGramScales
import Probability.CriticalPercolation.Harmonic.HomogeneousPoincare
import Probability.CriticalPercolation.Growth.HomogeneousCover
import Probability.CriticalPercolation.Growth.HomogeneousDimension
import Probability.CriticalPercolation.Harmonic.GraphWalkEnergy
import Probability.CriticalPercolation.Harmonic.GraphProjectedFunctions
import Probability.CriticalPercolation.Harmonic.GraphHarmonicCompactness
import Probability.CriticalPercolation.Classification.GraphCompactNormalClassification

namespace OAI

section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical

namespace CriticalPercolation.BondGraph
variable {V E : Type*} (G : BondGraph V E)

theorem no_percolation_at_criticality [Infinite V]
    (hconnected : G.fullGraph.Connected)
    (hlocal : G.LocallyFinite)
    (hquasi : G.QuasiTransitive)
    (hpc : G.criticalProbability < 1) :
    G.law G.criticalProbability G.percolates = 0 := by
  by_contra hper
  obtain ⟨o⟩ := hconnected.nonempty
  obtain ⟨d,hd,C,hconn,hinf,hloc,htrans,hscales,happrox,hnot⟩ :=
    G.main_failure_topological_classification_counterexample
      hconnected hlocal hquasi hpc hper o
  let u : MulAction.orbit G.Aut o := ⟨o,MulAction.mem_orbit_self o⟩
  apply hnot
  exact GraphTopology.compact_open_virtually_nilpotent_quotient_of_sparse_polynomial
    (G.orbitPower o (2*C+1)) hconn hloc htrans u (d+1) (fun R => by
      obtain ⟨n,hn,hp⟩ := hscales R
      exact ⟨n,hn,hp u⟩)

end CriticalPercolation.BondGraph

end
end

end OAI
