import Mathlib

namespace SteinbergRankThree
open MeasureTheory Set

structure IsCut {H A : Type} [MeasurableSpace H] [Ring A] (rank : A → ℝ) (μ : Measure H) (e : Set H → A) : Prop where
  univ : e univ = 1
  inter {Z Z'} : MeasurableSet Z → MeasurableSet Z' → e (Z ∩ Z') = e Z * e Z'
  union {Z Z'} : MeasurableSet Z → MeasurableSet Z' → Disjoint Z Z' → e (Z ∪ Z') = e Z + e Z'
  rank_eq {Z} : MeasurableSet Z → rank (e Z) = μ.real Z

class Transversal (Γ H : Type) [Group Γ] [MulAction Γ H] [TopologicalSpace H] [MeasureSpace H] : Prop where
  [countable : Countable Γ]
  [t2 : T2Space H]
  [locallyCompact : LocallyCompactSpace H]
  [secondCountable : SecondCountableTopology H]
  [borel : BorelSpace H]
  [finite : IsFiniteMeasureOnCompacts (volume : Measure H)]
  [continuous : ContinuousConstSMul Γ H]
  [invariant : SMulInvariantMeasure Γ H volume]
  dense : ∃ g : H, Dense (MulAction.orbit Γ g)

structure IsWindow {H : Type} [TopologicalSpace H] [MeasureSpace H] (Z : Set H) : Prop where
  measurable : MeasurableSet Z
  bounded : IsCompact (closure Z)
  pos : volume Z ≠ 0

end SteinbergRankThree
