import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.Grading.Defs

open MeasureTheory Set MetricLattice

namespace FontaineMazurTheory

variable {Λ : DepthSpace} {μ : Measure ℝ}

structure Ground.IsDistance (G : Ground Λ) (D : Grading G.Sub μ) : Prop where
  degGE : ∀ {A}, MeasurableSet A → (D A).DegGE 0
  pos : ∀ r > 0, D (Iio r) ≠ ⊥
  symm : ∀ {A}, MeasurableSet A →
    (G.copy₂ (show 0 ≠ 1 by decide)).sub (D A) = (G.copy₂ (show 1 ≠ 0 by decide)).sub (D A)
  indep : ∀ {A B}, MeasurableSet A → MeasurableSet B →
    val ((G.copy₂ (show 0 ≠ 1 by decide)).sub (D A) ⊓ (G.copy₂ (show 0 ≠ 2 by decide)).sub (D B)) =
      val (D A) * val (D B)
  triangle : ∀ a b,
    (G.copy₂ (show 0 ≠ 1 by decide)).sub (D (Iic a)) ⊓ (G.copy₂ (show 0 ≠ 2 by decide)).sub (D (Iic b)) ≤
      (G.copy₂ (show 1 ≠ 2 by decide)).sub (D (Iic (a + b)))

structure Ground.Position (G : Ground Λ) (D : Set ℝ → G.Sub) where
  X : Type
  [metricSpace : MetricSpace X]
  [compactSpace : CompactSpace X]
  [measurableSpace : MeasurableSpace X]
  [borelSpace : BorelSpace X]
  law : Measure X
  [isProbabilityMeasure : IsProbabilityMeasure law]
  [isOpenPosMeasure : law.IsOpenPosMeasure]
  ξ : Grading G.Sub law
  degGE : ∀ {A}, MeasurableSet A → (ξ A).DegGE 0
  pair : Grading G.Sub (law.prod law)
  pair_prod : ∀ {A B}, MeasurableSet A → MeasurableSet B →
    pair (A ×ˢ B) = G.tensor.left (ξ A) ⊓ G.tensor.right (ξ B)
  pair_dist : ∀ {C}, MeasurableSet C → pair {x | dist x.1 x.2 ∈ C} = D C

open Ground.Position in
attribute [instance] metricSpace compactSpace measurableSpace borelSpace Ground.Position.isProbabilityMeasure
  isOpenPosMeasure

end FontaineMazurTheory
