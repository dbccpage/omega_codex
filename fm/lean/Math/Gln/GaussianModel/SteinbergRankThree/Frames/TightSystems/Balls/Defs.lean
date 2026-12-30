import Gln.GaussianModel.SteinbergRankThree.Surface.Profile

namespace SteinbergRankThree
open Maass Filter Topology

def HasBalls (G : HaarGroup) : Prop := ∃ C : ℕ, ∃ᶠ β : Profile G in thin G, ∀ U ∈ thin G, ∀ V ∈ 𝓝ˢ (tsupport β), ∀ᶠ ε : ℝ in 𝓝[>] 0,
  ∃ α ∈ U, ∃ β' : Profile G, Margin β α β' ∧ β ≤ β' ∧ tsupport β' ⊆ V ∧ β'.area ≤ β.area + ε ∧ ε ^ C ≤ α.area

end SteinbergRankThree
