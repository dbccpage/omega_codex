import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Zassenhaus.Main

namespace SteinbergRankThree

open Topology

variable [Datum]

theorem ArchimedeanGroup₂.exists_generators {O : Set ArchimedeanGroup₂} (h : O ∈ 𝓝 1) : ∃ s : Finset ArchimedeanGroup₂, ↑s ⊆ O ∧ ∃ W ∈ 𝓝 (1 : ArchimedeanGroup₂),
    ∀ H : Subgroup ArchimedeanGroup₂, IsClosed (H : Set ArchimedeanGroup₂) → (∀ g ∈ s, ∃ h ∈ H, g⁻¹ * h ∈ W) → H = ⊤ := Zassenhaus.exists_generators h

end SteinbergRankThree
