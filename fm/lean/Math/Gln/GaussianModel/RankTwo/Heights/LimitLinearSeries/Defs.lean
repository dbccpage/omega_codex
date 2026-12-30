import Gln.GaussianModel.RankTwo.Heights.Frames.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Defs

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

def Legs.HasExactBlocks (𝓛 : Legs S j) {𝓢 : Component.Surface 𝓛.K 𝓛.Q.P} (𝓕 : Complete.Frames 𝓢) : Prop :=
  ∀ a > 0, ∀ b > 0, ∀ 𝒳 : ℝ → Set _, (∀ c > 0, 𝒳 c ∈ 𝓕.frames a c) → ∀ ζ > 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ δ > 0,
    ∃ s D, Plain ζ δ ![b, a] s ∧ Degrees S j (fun _ => ζ) D ∧ ∀ᶠ p in 𝓛.late y z z, 𝓛.Likely ζ fun u =>
      ∃ c M, |c - b * u.1.exp| ≤ ζ ∧ 𝓛.IsLattice u D M ∧ (∀ x, M.rank x = D.rank) ∧
        ∀ O (G N : Space 𝓛.K 𝓛.Q.P), 𝓛.Reduces u p.1 O → G.IsConst → N.Valid → N.toSample₂ = O * (M * 𝓛.plain u s) * G.toSample₂ →
          ⟨N, p.2 / u.1.exp⟩ ∈ 𝒳 c ∧ N.toSample₂.BalancedAt 𝓛.Q.w 1 ζ (b * a * p.2)

end RankTwoForms.Heights
