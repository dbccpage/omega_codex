import Gln.GaussianModel.RankTwo.Heights.Frames.Defs

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

def Legs.HasGauss (𝓛 : Legs S j) : Prop := ∀ ⦃ε θ : ℝ⦄ (C : ℝ), 0 < ε → 0 < θ → ∀ᶠ s : ℝ in atTop, ∀ t : Finset (Sys (Fun E)),
  ∃ Z, ∃ μ > 0, (∀ i, 𝓛.HasSize i (s ^ (1 + ε)) Z) ∧
    (∀ X ∈ t, Degrees S j (fun _ => C * s) X → (Z * X).hull (surface S j).const (μ / ε) ≤ (1 + ε) * μ) ∧
    𝓛.Likely ε fun u => ∀ Y, 𝓛.Reduces u Z Y → Y.BalancedAt 𝓛.γ θ ε μ

end RankTwoForms.Heights
