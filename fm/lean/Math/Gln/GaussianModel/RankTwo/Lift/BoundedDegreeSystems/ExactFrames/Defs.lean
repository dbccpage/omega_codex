import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.FrameHullBounds
import Gln.GaussianModel.RankTwo.Heights.Frames.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Heights Lift Points Set Filter Topology

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type}

@[simps] def Heights.Space.amb (N : Space K P) : Amb K P := ⟨N.sites, N.lat, N.kernel, N.rank, fun _ => 0, 0, 0⟩

namespace Samp
variable (X Y : Samp K P) (w γ : Weight P) (𝒰 : Set (Set P)) (κ a b A H ε : ℝ)

protected def Hulls : Prop := ∀ N : Space K P, N.Valid → N.toSample₂ = X → N.amb.Hulls w γ 𝒰 κ a b H ε

protected def Maximum : Prop := ∀ N : Space K P, N.Valid → N.toSample₂ = X → N.amb.Maximum w γ 𝒰 H ε

protected def Matches : Prop := ∀ N V : Space K P, N.Valid → V.Valid → Disjoint N.sites V.sites → N.toSample₂ = X → V.toSample₂ = Y →
  N.amb.Matches V.amb γ κ a b A H ε

end Samp
end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

def Heights.Huge.IsExact (ℋ : Huge S j) (𝒰 : Set (Set Lattices.Lat)) (H ε δ r κ : ℝ) (u : MainLog) (M : Samp ℋ.K ℋ.Q.P) : Prop :=
  ∀ m k : ℕ, m * δ ∈ Icc H⁻¹ H → k * δ ∈ Icc H⁻¹ H →
    let X := M * ℋ.plain u (blocks δ r m k)
    let 𝒱 := preimage ℋ.Q.plane '' 𝒰
    X.Hulls ℋ.Q.w ℋ.γ 𝒱 (κ / u.1.exp) (k * δ) (u.1.exp * (m * δ)) H ε ∧ X.Maximum ℋ.Q.w ℋ.γ 𝒱 H ε ∧ ∀ n : ℕ, n * δ ∈ Icc H⁻¹ H →
      X.Matches (ℋ.plain u (blocks δ r 0 n)) ℋ.γ (κ / u.1.exp) (k * δ) (u.1.exp * (m * δ)) (n * δ) H ε

def Heights.Legs.HasExact (𝓛 : Legs S j) : Prop := ∀ H ≥ 1, ∀ ε > 0, ∀ z > 0, ∀ 𝒰 : Set (Set Lattices.Lat), 𝒰.Finite → (∀ U ∈ 𝒰, MeasurableSet U) →
  ∃ᶠ δ in 𝓝[>] 0, ∃ᶠ r in atTop, ∃ᶠ p in bases S j z, ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∃ M, 𝓛.Holds u p.1 M ∧ 𝓛.IsExact 𝒰 H ε δ r p.2 u M.toSample₂

end RankTwoForms
