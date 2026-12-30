import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.NearScales.Defs

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology MeasureTheory Points Heights Heights.Complete
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {𝓢 : Component.Surface K Q.P} (𝓕 : Complete.Frames 𝓢)

def Padded : Prop := ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 3), ∃ ξ > 0, ∀ ν > 0, ∃ y > 0, ∀ᶠ q : ℝ × ℕ in 𝓝[>] 0 ×ˢ atTop,
  ∀ d ≥ 0, ∀ᶠ σ in atTop, ∀ s, Member.degree s 0 ≤ d → Member.degree s 1 ≤ ξ * σ → ∀ τ : Kind, τ.Valid → τ.k = τ.b → ν * σ ≤ τ.a → τ.b ≤ y * σ →
    ∫ Λ, τ.m Λ ≤ τ.b → ∀ μ ≥ (τ.a + σ) * (τ.b + 2 - (∫ Λ, τ.m Λ) + d), ∃ η > 0, ∀ᶠ X in 𝓕.frames τ.a τ.b, ∀ (V : Heights.Space K Q.P) Y, V.Valid →
      V.toSample₂ = Q.plain s * (Q.near σ).plain (box 1 q.1 q.2) → Disjoint V.sites X.sites → Y ≤ X.lat → Lies V.sitesᶜ Y → X.defect 𝓢 τ.m τ.k Y ≤ η →
        (V • X).hull 𝓢 (τ.k + 1) (μ / ε) (V.lat * Y) ≤ (1 + 9 * ε) * μ

end RankTwoForms.Congruence.Fibre
