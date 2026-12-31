import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EffectiveIdealBound : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (𝔥 𝔫 : Lie g) τ N, Nor 𝔥 τ → Nor 𝔫 τ → 𝔫 ≤ 𝔥 → 𝔥 ≤ 𝔫.normalizer →
  (∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A}) →
  Den (𝔥 : Set (Mat g ℚ)) N → ∃ N' ≤ (N + 2) ^ c, Den (𝔫 : Set (Mat g ℚ)) N'

end SiegelZilberPink
