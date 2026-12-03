import Mathlib
import Topology.ArtinGroups.Complexes.Differential
import Topology.ArtinGroups.Complexes.Middle
import Topology.ArtinGroups.Complexes.Subrepresentation
import Topology.ArtinGroups.Cancellation.Remainder
import Topology.ArtinGroups.Harmonic.CartanPairingSymm
import Topology.ArtinGroups.Cancellation.CornerInverse
import Topology.ArtinGroups.Complexes.PositiveTwistHomotopy
import Topology.ArtinGroups.Cancellation.ReducedDifferential
import Topology.ArtinGroups.Complexes.MinimalEmbedding
import Topology.ArtinGroups.Complexes.Test
import Topology.ArtinGroups.Complexes.InverseTwistMap
import Topology.ArtinGroups.Complexes.CorrectionBoundary
import Topology.ArtinGroups.Complexes.FrameModelNegativeHom
import Topology.ArtinGroups.Complexes.FrameCappedInjection
import Topology.ArtinGroups.Complexes.CoefficientIncoming
import Topology.ArtinGroups.Harmonic.SwitchIndex
import Topology.ArtinGroups.Functors.Path
import Topology.ArtinGroups.Functors.TestIndex
import Topology.ArtinGroups.Complexes.PureSupportedCycles
import Topology.ArtinGroups.Functors.SupportedCycles
import Topology.ArtinGroups.Complexes.ReindexConeIsomorphism
import Topology.ArtinGroups.Functors.ComplexPureLayer
import Topology.ArtinGroups.Diagrams.Circle
import Topology.ArtinGroups.Harmonic.FusionOrbitCapMove
import Topology.ArtinGroups.Complexes.LowMatrix
import Topology.ArtinGroups.Functors.ComplexLowerTruncation
import Topology.ArtinGroups.Complexes.ColorReduction
import Topology.ArtinGroups.Geometry.SphericalChamberConvexHull
import Topology.ArtinGroups.Harmonic.FusionIntegralCartan
import Topology.ArtinGroups.Harmonic.IntegralRowReflectApply
import Topology.ArtinGroups.Realizations.WeightChainCover
import Topology.ArtinGroups.Complexes.Cone
import Topology.ArtinGroups.Complexes.PositiveTwistUnshiftedLayer
import Topology.ArtinGroups.Realizations.WeightedCounts
import Topology.ArtinGroups.Harmonic.Stage
import Topology.ArtinGroups.Harmonic.Contradiction
import Topology.ArtinGroups.Complexes.ProbeOrbitLevelDual
import Topology.ArtinGroups.Harmonic.ProbeActionTotalHom
import Topology.ArtinGroups.Functors.OrbitHomZeroAbove
import Topology.ArtinGroups.Complexes.ProbeOrbitGeneratorExterior
import Topology.ArtinGroups.Harmonic.SphericalPositiveCommonMultiple
import Topology.ArtinGroups.Harmonic.PositiveGradientStep
import Topology.ArtinGroups.Realizations.LiftedWeightStar
import Topology.ArtinGroups.Realizations.CellIndexTypeInjective
import Topology.ArtinGroups.Coxeter.VertexCoxeterFace
import Topology.ArtinGroups.Geometry.FiniteSetCenter
import Topology.ArtinGroups.Realizations.SalvettiProjection

namespace OAI

namespace HarmonicArtin
universe u
variable {S : Type u} [Finite S] (M : CoxeterMatrix S)

theorem standard_salvetti_universal_cover_contractible :
    letI : Fintype S := Fintype.ofFinite S
    letI : DecidableEq S := Classical.decEq S
    IsCoveringMap (sourceSalvettiProjection M) ∧
    Function.Surjective (sourceSalvettiProjection M) ∧
    SimplyConnectedSpace (SalvettiCover M) ∧
    ContractibleSpace (SalvettiCover M) := by
  let : Fintype S := Fintype.ofFinite S
  let : DecidableEq S := Classical.decEq S
  exact sourceSalvettiProjection_universal M

end HarmonicArtin

end OAI
