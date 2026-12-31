import Gln.GaussianModel.Ramanujan.LengthCategory.ColourMeasures

namespace RamanujanBound.Colours
open Function Finset
open scoped symmDiff

variable {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) {Γ : Type*} [Group Γ] [MulAction Γ Ω] [𝒞.Invariant Γ]

structure IsCells {ι : Type} [Fintype ι] (c : ι → 𝒞) (G : Finset Γ) (ε : ℝ) (D : ℕ) (𝔅 : Finset 𝒞) (ε' : ℝ) : Prop where
  disjoint : Pairwise (Disjoint on c)
  cover : 𝒞.mass (univ.sup c)ᶜ ≤ ε
  fine : ∀ B ∈ 𝔅, ∃ s : Finset ι, 𝒞.mass ((B ⊓ univ.sup c) ∆ s.sup c) ≤ ε'
  meets : ∀ γ ∈ G, ∀ i, #{j | 𝒞.mass (γ • c i ⊓ c j) ≠ 0} ≤ D

variable (Γ) in
class FiniteEntropy : Prop where
  out (G : Finset Γ) : ∀ ε > 0, ∃ D, ∀ 𝔅, ∀ ε' > 0, ∃ (ι : Type) (_ : Fintype ι) (c : ι → 𝒞), 𝒞.IsCells c G ε D 𝔅 ε'

end RamanujanBound.Colours
