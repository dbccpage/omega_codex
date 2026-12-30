import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Defs
import Gln.GaussianModel.RankTwo.Points.Skew.Defs
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Defs
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.EvenPowers

noncomputable section
abbrev RankTwoForms.Heights.Complete.box (z b : ℝ) (n : ℕ) : Multiset Member := Member.block 0 z b n + Member.block 1 z b n

namespace RankTwoForms.Heights.Complete.Frames
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {𝓢 : Surface K Q.P} (𝓕 : Frames 𝓢)

def NearBoxes : Prop := ∀ ε > 0, ∃ c > 0, ∀ z, ∀ ζ ∈ Set.Ioc 0 (c * z), ∀ᶠ b in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ θ > 0, ∀ᶠ σ in atTop,
  ∀ᶠ X in 𝓕.frames (ζ * σ) ζ, ∀ (V : Space K Q.P) C k, V.Valid → V.toSample₂ = (Q.near σ).plain (box z b n) → Disjoint V.sites X.sites →
    C ≤ X.lat → Lies V.sitesᶜ C → X.share 𝓢.g (fun _ => k) C ≤ c * θ → (1 - c) * θ * (ζ ^ 2 * σ) ≤ X.hull 𝓢 (k + θ) (ζ ^ 2 * σ) C →
      (1 - ε) * θ * (z ^ 2 * σ) ≤ (V • X).hull 𝓢 (k + θ) (z ^ 2 * σ) (V.lat * C)

structure Algebraic : Prop where
  absorbs {a b Λ ε : ℝ} {Z : Sys Ω} {v Y} : 0 < a → 0 < b → 0 < Λ → 0 < ε → Z.Over S.const ⊤ → v ∈ ({𝓢.w, 𝓢.g} : Set _) →
    Q.Evaluates v (sysOver S f Z) Y → ∀ᶠ X in 𝓕.frames a b, (X.toSample₂ * Y).hull v (Λ * X.κ) ≤ (S.hull Z ![b, a] Λ + ε) * (X.κ * (X.rank * Z.rank))
  fibre {a b ε : ℝ} : 0 < a → 0 < b → 0 < ε → ∃ᶠ X in 𝓕.frames a b, (a * b - ε) * (X.κ * X.rank) ≤ (X.toSample₂.map red).hull 𝓢.w (a * b * X.κ) ∧
    𝓢.grids.swap.RowBound X.toSample₂ (a + ε) ∧ ∃ s σ O t, 𝓢.Piece s σ O ∧ (O * Q.plain t).Iso X.toSample₂ ∧ Member.degree s 0 / σ + Member.degree t 0 ≤ b + ε

end RankTwoForms.Heights.Complete.Frames
