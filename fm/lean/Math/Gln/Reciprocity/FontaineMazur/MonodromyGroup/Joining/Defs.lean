import Gln.Reciprocity.FontaineMazur.MonodromyGroup.RandomBranchSample.Defs

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} (P : PrimeDepths Λ) (𝓠 : Filter ℕ)

def IsLetter (σ t : ℝ) (y : ℝ → G.Sub) (s : Set (ℕ ⊕ ℕ)) (W : ℝ → G.Sub) : Prop :=
  ∃ A : ℝ → G.Sub, Algebraic P atTop 𝓠 A ∧ (∀ u, G.IsSupportedOnFactors s (A u)) ∧ (Closes P σ t y A W ∨ W = fun u => G.tensor.right (A u))

end FontaineMazurTheory.Monodromy
