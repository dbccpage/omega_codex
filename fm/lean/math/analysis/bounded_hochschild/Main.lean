import analysis.bounded_hochschild.ProperlyInfinitePrimitives
import analysis.bounded_hochschild.AveragedBarFaces
import analysis.bounded_hochschild.NormalBarOperators
import analysis.bounded_hochschild.MatrixBarLimits
import analysis.bounded_hochschild.BarInsertionFormula
import analysis.bounded_hochschild.CountableMatrixProjection
import analysis.bounded_hochschild.AlgebraicMatrixPrimitives
import analysis.bounded_hochschild.MultimodularInsertion
import analysis.bounded_hochschild.MatrixAverageLimits
import analysis.bounded_hochschild.NormalCochainTransport
import analysis.bounded_hochschild.FiniteGroupModuleAverages
import analysis.bounded_hochschild.CountableMatrixGroups
import analysis.bounded_hochschild.MultimodularGenerators
import analysis.bounded_hochschild.NormalMultimodularClosure
import analysis.bounded_hochschild.CountableMatrixPrimitives
import analysis.bounded_hochschild.MultimodularMatrixBound
import analysis.bounded_hochschild.CompletelyBoundedPrimitives
import analysis.bounded_hochschild.RightModuleProjection
import analysis.bounded_hochschild.Conditional
import analysis.bounded_hochschild.CentralVanishing
import analysis.bounded_hochschild.TracialDecomposition
import analysis.bounded_hochschild.AbelianPrimitives
import analysis.bounded_hochschild.OperatorTypeI
import analysis.bounded_hochschild.AbelianTypeI
import analysis.bounded_hochschild.FiniteCentralDecomposition
import analysis.bounded_hochschild.TypeICentralDecomposition
import analysis.bounded_hochschild.CenterAveragingReduction
import analysis.bounded_hochschild.NormalStatePartitions
import analysis.bounded_hochschild.TraceFreeComparison
import analysis.bounded_hochschild.TypeIICharacterization
import analysis.bounded_hochschild.FiniteIncreasingComparison
import analysis.bounded_hochschild.NormalOrbitHull
import analysis.bounded_hochschild.NormalOrderIntervals
import analysis.bounded_hochschild.OrthogonalProjectionSums
import analysis.bounded_hochschild.PositiveCompleteAdditivity
import analysis.bounded_hochschild.WeakPredual
import analysis.bounded_hochschild.MinimalIsometricOrbit
import analysis.bounded_hochschild.FiniteTracialDecomposition
import analysis.bounded_hochschild.HomogeneousTypeIPrimitives
import analysis.bounded_hochschild.FiniteTypeIVanishing
import analysis.bounded_hochschild.ClassicalVanishingReduction
import analysis.bounded_hochschild.InfiniteMatrixColumns
import analysis.bounded_hochschild.ProperlyInfiniteMatrixSystems
import analysis.bounded_hochschild.MatrixAmplification
import analysis.bounded_hochschild.CompletelyBoundedRows
import analysis.bounded_hochschild.MinimalRightAverages
import analysis.bounded_hochschild.RightModuleFixedPoints
import analysis.bounded_hochschild.WeakCompletelyBoundedClosure
import analysis.bounded_hochschild.NormalGNSWeakTopology
import analysis.bounded_hochschild.NormalGNSMatrices
import analysis.bounded_hochschild.StinespringEmbedding
import analysis.bounded_hochschild.UnitalPositiveExtension
import analysis.bounded_hochschild.PositiveUnitBlocks
import analysis.bounded_hochschild.CompletelyBoundedFactorization
import analysis.bounded_hochschild.NormalFactorCandidates
import analysis.bounded_hochschild.RepresentedAveragingConvexity
import analysis.bounded_hochschild.AveragingOrbitFactorization
import analysis.bounded_hochschild.InfiniteAveragingLimits
import analysis.bounded_hochschild.InfiniteInvariantFamilies
import analysis.bounded_hochschild.InfiniteRepresentedFamilies
import analysis.bounded_hochschild.CentralSupportNormalizedRows
import analysis.bounded_hochschild.PositiveProjectionGap
import analysis.bounded_hochschild.RightModuleAveragingExistence
import analysis.bounded_hochschild.SimultaneousModuleAverages

namespace OAI

noncomputable section

namespace BoundedHochschild
namespace KadisonRingrose

open scoped ComplexOrder

universe u

/-- Every bounded higher cocycle on a von Neumann algebra has a bounded
primitive. No complete-boundedness or normality assumption is required. -/
theorem bounded_primitive
    {M X : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) {n : ℕ} (f : Cochain M (n + 2))
    (hf : differential f = 0) :
    ∃ g : Cochain M (n + 1), differential g = f := by
  obtain ⟨g, hg⟩ := primitive_of_properlyInfinite_input e properlyInfiniteVanishingInput f
    ((differential_eq_zero_iff f).mp hf)
  refine ⟨g, ?_⟩
  ext x
  simpa only [differential_apply] using hg x

/-- Theorem 1.1: ordinary bounded Hochschild cohomology vanishes in every
degree at least two, with the actual image of the differential. -/
theorem vanishing
    {M : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M] [WStarAlgebra M]
    (k : ℕ) (hk : 2 ≤ k) :
    (∀ f : Cochain M k, differential f = 0 →
      ∃ g : Cochain M (k - 1), incomingDifferential M k g = f) ∧
    Subsingleton (Cohomology M k) := by
  obtain ⟨X, hX, hXS, hXC, ⟨e⟩⟩ := WStarAlgebra.exists_predual (M := M)
  let := hX
  let := hXS
  let := hXC
  exact vanishing_of_published_inputs (centralDecompositionInput e) classicalVanishingInput k hk

/-- A separately normal higher cocycle on a tracial type II₁ algebra has an
actual bounded primitive with norm at most its own norm. -/
theorem normal_tracial_primitive
    {M X : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) (τ : M →ₚ[ℂ] ℂ)
    (hτ : TraceInPredual e τ) (htr : ∀ a b : M, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : M, τ (star a * a) = 0 → a = 0) (h1 : τ 1 = 1)
    (hII : PopaTypeII.NoTypeICentralPart M) {n : ℕ}
    (f : Cochain M (n + 2)) (hf : differential f = 0)
    (hn : SeparatelyNormal e f) :
    ∃ g : Cochain M (n + 1), ‖g‖ ≤ ‖f‖ ∧ differential g = f := by
  obtain ⟨g, hgn, hg⟩ := source_tracial_primitive e τ hτ htr hfaith h1 hII f
    ((differential_eq_zero_iff f).mp hf)
    ((separatelyNormal_iff_tracialSeparatelyNormal e f).mp hn)
  refine ⟨g, hgn, ?_⟩
  ext x
  simpa only [differential_apply] using hg x

end KadisonRingrose
end BoundedHochschild

end

end OAI
