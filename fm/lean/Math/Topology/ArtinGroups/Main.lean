import Mathlib
import topology.artin_groups.complexes.Differential
import topology.artin_groups.complexes.Middle
import topology.artin_groups.complexes.Subrepresentation
import topology.artin_groups.cancellation.Remainder
import topology.artin_groups.harmonic.CartanPairingSymm
import topology.artin_groups.cancellation.CornerInverse
import topology.artin_groups.complexes.PositiveTwistHomotopy
import topology.artin_groups.cancellation.ReducedDifferential
import topology.artin_groups.complexes.MinimalEmbedding
import topology.artin_groups.complexes.Test
import topology.artin_groups.complexes.InverseTwistMap
import topology.artin_groups.complexes.CorrectionBoundary
import topology.artin_groups.complexes.FrameModelNegativeHom
import topology.artin_groups.complexes.FrameCappedInjection
import topology.artin_groups.complexes.CoefficientIncoming
import topology.artin_groups.harmonic.SwitchIndex
import topology.artin_groups.functors.Path
import topology.artin_groups.functors.TestIndex
import topology.artin_groups.complexes.PureSupportedCycles
import topology.artin_groups.functors.SupportedCycles
import topology.artin_groups.complexes.ReindexConeIsomorphism
import topology.artin_groups.functors.ComplexPureLayer
import topology.artin_groups.diagrams.Circle
import topology.artin_groups.harmonic.FusionOrbitCapMove
import topology.artin_groups.complexes.LowMatrix
import topology.artin_groups.functors.ComplexLowerTruncation
import topology.artin_groups.complexes.ColorReduction
import topology.artin_groups.geometry.SphericalChamberConvexHull
import topology.artin_groups.harmonic.FusionIntegralCartan
import topology.artin_groups.harmonic.IntegralRowReflectApply
import topology.artin_groups.realizations.WeightChainCover
import topology.artin_groups.complexes.Cone
import topology.artin_groups.complexes.PositiveTwistUnshiftedLayer
import topology.artin_groups.realizations.WeightedCounts
import topology.artin_groups.harmonic.Stage
import topology.artin_groups.harmonic.Contradiction
import topology.artin_groups.complexes.ProbeOrbitLevelDual
import topology.artin_groups.harmonic.ProbeActionTotalHom
import topology.artin_groups.functors.OrbitHomZeroAbove
import topology.artin_groups.complexes.ProbeOrbitGeneratorExterior
import topology.artin_groups.harmonic.SphericalPositiveCommonMultiple
import topology.artin_groups.harmonic.PositiveGradientStep
import topology.artin_groups.realizations.LiftedWeightStar
import topology.artin_groups.realizations.CellIndexTypeInjective
import topology.artin_groups.coxeter.VertexCoxeterFace
import topology.artin_groups.geometry.FiniteSetCenter
import topology.artin_groups.realizations.SalvettiProjection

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
