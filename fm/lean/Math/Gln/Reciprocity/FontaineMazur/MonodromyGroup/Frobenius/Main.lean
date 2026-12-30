import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Marks.Defs
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frobenius.Uniqueness

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {X Y K : Type} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {𝔪 : Measure X} [IsProbabilityMeasure 𝔪] [𝔪.IsOpenPosMeasure] [MetricSpace Y]
  [Group K] [CompactGroup K] [MulAction K X] [ContinuousSMul K X] [IsIsometricSMul K X] {𝓜 : Filter (Set X → ℝ → G.Sub)}
  {V V' : Frobenius P K} {y : X → ℝ → G.Sub} {q 𝓠 : Filter ℕ}

theorem exists_frobenius [G.SplitPlaces] [FaithfulSMul K X] (base : G.HasBaseCurve P) {rel : X → X → Y}
    (continuous : Continuous rel.uncurry) (invariant : ∀ (g : K) x y, rel (g • x) (g • y) = rel x y)
    (diagonal : ∀ x y z, rel x y = rel z z → x = y)
    (full : ∀ f : X → X, (∀ x y, rel (f x) (f y) = rel x y) → ∃ g : K, ∀ x, f x = g • x)
    (moving : IsMoving P 𝓜 𝔪) (relates : Relates P 𝓜 rel) :
    ∃ V : Frobenius P K, V.Moves atTop 𝓜 ∧ ∀ p, p.Prime → Separated P 𝓜 (pure p) → V.Moves (pure p) 𝓜 :=
  (LocalStep.Setup.exists_moves ⟨base, continuous, diagonal, full, moving, relates⟩).imp fun _ h =>
    ⟨h _ (relates.separated base moving continuous diagonal), fun _ _ => h _⟩

end FontaineMazurTheory.Monodromy
