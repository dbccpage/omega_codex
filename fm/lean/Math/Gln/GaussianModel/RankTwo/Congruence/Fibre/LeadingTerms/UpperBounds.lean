import Gln.GaussianModel.RankTwo.Congruence.Defs
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Defs

namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass Points Descent ValuedField Filter Topology Heights.Complete
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {𝓢 : Component.Surface K Q.P} {φ : Lattices.Lat → ℝ}

variable (𝓢) in
structure Absorbed (𝒦 : Kinds φ) (X : ℕ → Frame K Q.P) (Z : ℕ → Samp K.Res Q.P) : Prop where
  dim_le : ∀ Λ > 0, ∀ η > 0, ∀ᶠ k in atTop, (Z k).hull 𝓢.g (Λ * (𝒦.r k ^ 2 * (X k).κ)) ≤ (𝒦.n k ^ 2 + η) * (𝒦.r k ^ 2 * (X k).κ * (X k).rank)
  hull_le (t) {η Λ : ℝ} : 0 < η → 0 ≤ Λ → ∀ᶠ γ in 𝓝[>] 0, ∀ a ≥ γ⁻¹, ∀ b ≥ γ⁻¹, ∀ᶠ p in late, ∀ s, Member.degree s 0 ≤ b → Member.degree s 1 ≤ γ * a →
    ∀ᶠ x : ℕ × ℝ in atTop ×ˢ 𝓝 1, letI κ := a * b * (𝒦.r x.1 ^ 2 * (X x.1).κ)
      (Z x.1 * (((Q.turn t).near (x.2 * 𝒦.r x.1 ^ 2)).plain (blocksOf p 0 a + s)).map red).hull 𝓢.g (Λ * κ) ≤
        (1 + η) * (κ * (X x.1).rank / 2 ^ (blocksOf p 0 a + s).card)

def Absorbs (𝓕 : Frames 𝓢) : Prop := ∃ slow, Tendsto slow atTop atTop ∧ ∀ φ, IsType φ → (∀ Λ, |φ Λ| ≤ 1 / 4) → ∀ 𝒦 : Kinds φ,
  (∀ᶠ k in atTop, 𝒦.C k ≤ slow (𝒦.r k)) → ∃ (ℓ : ℕ → ℝ) (𝒳 : ℕ → Set _), (∀ k, 0 < ℓ k ∧ 𝒳 k ∈ 𝓕.frames (𝒦.kind k).a (𝒦.kind k).b) ∧
    ∀ (X : ℕ → Frame K Q.P) (M N : ℕ → K.Mod Unit) (c : ∀ k, Fibre.Chart (N k)), (∀ k, (X k).Valid) →
      (∀ᶠ k in atTop, X k ∈ 𝒳 k ∧ Fibre.Between 𝓢 (X k) (𝒦.kind k).m (𝒦.kind k).k 0 (ℓ k) (M k) ∧ M k ≤ N k ∧ N k ≤ (X k).lat) →
        Absorbed Q 𝓢 𝒦 X fun k => (c k).fibre (X k).kernel (M k)

end RankTwoForms.Congruence.Fibre
