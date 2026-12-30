import Gln.GaussianModel.Foundations.PlanarCrossing.Defs

namespace RamanujanBound.HardFields

open GaussianFoundations.Seed

def CrossingBuilt (p : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in Filter.atTop, ∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
    (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧
    ofInt (ZMod p) (crossing (2 ^ k)) ∈ Submodule.span (ZMod p) (ofInt (ZMod p) '' (𝓕 : Set _))

end RamanujanBound.HardFields
