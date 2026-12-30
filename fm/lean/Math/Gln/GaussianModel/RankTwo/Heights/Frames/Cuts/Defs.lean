import Gln.GaussianModel.RankTwo.Heights.Frames.Defs
import Gln.GaussianModel.RankTwo.Foundations.Cuts.IteratedCuts
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Rank

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Set

structure IsBlock (i : Fin 2) (δ A : ℝ) (V : Multiset Member) : Prop extends Plain δ δ (Pi.single i A) V where
  across : (V.map (·.sizeIn i.rev)).sum ≤ δ

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

structure PlainFlat : Prop where
  seeded : Moderate fun η ζ => ∀ H, ∀ σ > 0, ∀ r ≥ ζ⁻¹, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ a s, (∀ i, a i ∈ Icc σ H) → Plain (ζ * σ) δ a s → HasSeed r σ s →
    (1 - η) * (a 0 * a 1) ≤ (surface S j).hull (prod S j s) (fun _ => y) (a 0 * a 1)
  exact : ∀ H, ∀ ε > 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ a s, (∀ i, a i ∈ Icc 0 H) → Plain δ δ a s →
    a 0 * a 1 - ε ≤ (surface S j).hull (prod S j s) (fun _ => y) (a 0 * a 1)

namespace Legs
variable {S j} (𝓛 : Legs S j)

def Widens (θ η c : ℝ) (V : Multiset Member) (X : Sys (Fun E)) : Prop := 𝓛.Likely η fun u => ∀ Y, 𝓛.Reduces u X Y →
  ∀ (Z : Samp 𝓛.K 𝓛.Q.P) (r ξ), ∀ μ ≥ 0, Z.HasRank 𝓛.Q.w r → (Z * 𝓛.plain u V).BalancedAt 𝓛.Q.w θ ξ μ → (Z * Y).BalancedAt 𝓛.Q.w θ (ξ + η) (c * μ)

structure HasWidths : Prop where
  plain : Moderate fun η ζ => ∀ H, ∀ σ ∈ Ioc 0 H, ∀ A ≥ H / ζ, ∀ᶠ δ in 𝓝[>] 0, ∀ i, ∀ a ∈ Icc (η * H) H, ∀ s V, Plain (ζ * σ) δ (Pi.single i a) s →
    Plain δ δ (Pi.single i A) V → ∃ D, Degrees S j (fun _ => η * σ) D ∧ 𝓛.Widens (η * H) η (a / A) V (D * prod S j s)
  thin : Moderate fun η ζ => ∀ H > 0, ∀ τ > 0, ∀ z > 0, ∀ A ≥ H / ζ, ∀ᶠ δ in 𝓝[>] 0, ∀ i, ∀ a ∈ Icc (η * H) H, ∀ X V, 𝓛.Thin i ζ (ζ * H) δ (along i a τ) X →
    Under S j δ (fun k => (1 + ζ) * along i a τ k) X → Plain δ δ (Pi.single i A) V → ∃ D, Degrees S j (fun _ => z) D ∧ 𝓛.Widens (η * H) η (a / A) V (D * X)

def HasCuts : Prop := Moderate fun η ζ => ∀ H, ∀ τ ∈ Ioc 0 (ζ * H), ∀ r ≥ ζ⁻¹, ∀ A ≥ H / ζ, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ i, ∀ a ∈ Icc (η * H) H,
  ∀ s V, Plain (ζ * τ) δ (along i a τ) s → HasSeed r τ s → (s.map (·.sizeIn i.rev)).sum ≤ ζ * H → IsBlock i δ A V →
  ∀ᶠ p in 𝓛.late y z z, 𝓛.Likely η fun u => ∀ N M : Space 𝓛.K 𝓛.Q.P, N.Valid → M.Valid → 𝓛.Reduces u (p.1 * prod S j s) N.toSample₂ → 𝓛.Reduces u (prod S j V) M.toSample₂ →
    Disjoint N.sites M.sites → ∀ T : Set Site, T.Countable → ∃ (U : Set Site) (J : _) (g : ℕ → _) (n : ℕ), U.Countable ∧ Disjoint T U ∧
      Spare (N.sites ∪ U) M.sites g ∧ (∀ k, Disjoint T (g k '' M.sites)) ∧ J ≤ N.source ∧ On (N.sites ∪ U ∪ M.sites) J ∧
      (∀ v ∈ 𝓛.means, v.share (N * M).kernel J ≤ η * (N * M).rank) ∧ n * M.rank * A ∈ Icc ((1 - η) * a) a ∧
      (1 - η) * H ≤ N.share 𝓛.Q.w (fun _ => H) (lat (cut g J (.range n) N.source))

def HasRoofs : Prop := Moderate fun η ζ => ∀ H > 0, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ (a) (s : Bool → _) (D : Bool → _) (t : Finset _),
  (∀ i, a i ∈ Icc 0 H) → (∀ k, Plain (ζ * H) δ a (s k)) → (∀ k, Degrees S j (fun _ => ζ * H) (D k)) → ∃ t', 𝓛.Likely η fun u =>
    ∀ X : Bool → Space 𝓛.K 𝓛.Q.P, (∀ k, (X k).Valid ∧ ∃ M, 𝓛.IsLattice u (D k) M ∧ (X k).toSample₂ = M * 𝓛.plain u (s k)) →
      Disjoint (X true).sites (X false).sites → ∀ T : Set Site, T.Countable → (∀ k, Disjoint T (X k).sites) →
      ∃ (B : Space 𝓛.K 𝓛.Q.P) (Q : Set Site) (Y : Bool → 𝓛.K.Sub Unit), (∃ Z, Z.Over (surface S j).const (surface S j).field ∧ 𝓛.Holds u Z B) ∧
        Q.Countable ∧ Disjoint B.sites Q ∧ Disjoint (T ∪ (X true * X false).sites) (B.sites ∪ Q) ∧
        (∀ k, Y k ≤ (X k * B).source ∧ On ((X k * B).sites ∪ Q) (Y k) ∧ (X k * B).rank ≤ rk (Y k) ∧
          (1 - η) * H ≤ (X k * B).share 𝓛.Q.w (fun _ => H) (lat (Y k))) ∧
        ∀ O κ, IsUpperBaseAt S j t' z O κ → ∀ Z ∈ t, ∀ b M, Degrees S j b Z → (∀ i, b i ≤ H) → 𝓛.Holds u (O * Z) M → M.sites ⊆ T →
          (∀ k, (M * X k).toSample₂.BalancedAt 𝓛.Q.w H ζ ((a 0 + b 0) * (a 1 + b 1) * κ)) →
          let W := M * (X true * X false * B)
          ∃ R, On (W.sites ∪ Q) R ∧ (∀ v ∈ 𝓛.means, v.share W.kernel R ≤ η * W.rank) ∧
            exc (M.source ⊓ ((X true).source ⊓ Y false ⊔ (X false).source ⊓ Y true)) R ≤ ((a 0 + b 0) * (a 1 + b 1) + η * H ^ 2) * κ * W.rank

end Legs
end RankTwoForms.Heights
