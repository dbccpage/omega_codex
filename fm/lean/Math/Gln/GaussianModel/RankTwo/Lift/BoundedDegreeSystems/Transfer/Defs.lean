import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.Defs

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lift Points Set Filter Topology

def Space.Spanned {K : Lin} [Tensor K] {P : Type} (N : Space K P) (w γ : Weight P) (κ μ ε : ℝ) : Prop :=
  ∃ R, On N.sites R ∧ exc N.source R ≤ (μ + ε) * (κ * N.rank) ∧ w.share N.kernel R + γ.share N.kernel R ≤ ε * N.rank

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

structure Huge.Models (ℋ : Huge S j) (𝒰 : Set (Set Lattices.Lat)) (u : MainLog) (V : Multiset Member) (κ : ℝ) (a : Fin 2 → ℝ) (A H ε : ℝ)
    (Y : Samp ℋ.K ℋ.Q.P) : Prop where
  hulls : Y.Hulls ℋ.Q.w ℋ.γ (preimage ℋ.Q.plane '' 𝒰) (κ / u.1.exp) (a 1) (u.1.exp * a 0) H ε
  maximum : Y.Maximum ℋ.Q.w ℋ.γ (preimage ℋ.Q.plane '' 𝒰) H ε
  matched : Y.Matches (ℋ.plain u V) ℋ.γ (κ / u.1.exp) (a 1) (u.1.exp * a 0) A H ε

def Legs.HasModels (𝓛 : Legs S j) : Prop := Moderate fun η ζ => ∀ r ≥ ζ⁻¹, ∀ 𝒰 : Set (Set Lattices.Lat), 𝒰.Finite → (∀ U ∈ 𝒰, MeasurableSet U) →
  ∀ A ∈ Icc η η⁻¹, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∃ V, IsBlock 1 δ A V ∧ ∀ a s D, (∀ i, a i ∈ Icc η η⁻¹) →
    Plain (ζ / (1 + r.log)) δ a s → HasSeed r η s → Degrees S j (fun _ => ζ) D → ∀ᶠ p in 𝓛.late y z z, 𝓛.Likely η fun u =>
      ∀ N : Space 𝓛.K 𝓛.Q.P, N.Valid → 𝓛.Reduces u (p.1 * D * prod S j s) N.toSample₂ →
        𝓛.Models 𝒰 u V p.2 a A η⁻¹ η N.toSample₂ ∧ N.Spanned 𝓛.Q.w 𝓛.γ (p.2 / u.1.exp) (a 1 * (u.1.exp * a 0)) η

def Legs.HasBaseFrames (𝓛 : Legs S j) : Prop := Moderate fun η ζ => ∀ H ≥ 1, ∀ σ ∈ Ioc 0 ζ, ∀ᶠ z in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, ∀ a s s₀,
  (∀ i, a i ∈ Icc (η * H) H) → Plain (ζ * σ) δ a s → Plain δ δ (fun _ => σ) s₀ → ∀ᶠ p in bases S j z, 𝓛.Likely η fun u =>
    ∀ M, 𝓛.IsBaseOn u σ δ s₀ p M → (M.toSample₂ * 𝓛.plain u (s₀ + s)).BalancedAt 𝓛.Q.w H η (a 0 * a 1 * p.2)

end RankTwoForms.Heights
