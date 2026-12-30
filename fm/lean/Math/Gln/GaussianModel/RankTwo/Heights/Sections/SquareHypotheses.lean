import Gln.GaussianModel.RankTwo.Heights.Sections.Defs

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter ValuedField

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

structure Legs.RawSections (𝓛 : Legs S j) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  fills {A : E.Sub Unit} {U : Set Site} {h θ v M ε : ℝ} : 𝓛.BothSizesLeCost h A → On U A → U.Countable → 0 < h → 0 < θ → θ ≤ v → v ≤ M → 0 < ε →
    ∃ T Z Γ, Disjoint U T ∧ 𝓛.Scalar T (C * (M * v / θ)) Z ∧ 𝓛.Sized 1 ((1 - rk Z) * (C * v)) (Fun.const E Z) ∧ 𝓛.neutral Γ ∧
      𝓛.Obeys T Z M ε Γ A ∧
      ∀ mean, IsUniform 𝓛.lo 𝓛.hi mean → (1 - rk Z) * (rk A - h / v - ε) ≤ mean fun u => excMod θ (𝓛.emb u Γ) (𝓛.emb u Z)
  power {τ ε : ℝ} : 0 < τ → 0 < ε → ∃ T Z Γ, 𝓛.Scalar T (C * τ) Z ∧ 𝓛.neutral Γ ∧ ∀ mean, IsUniform 𝓛.lo 𝓛.hi mean →
    (mean fun u => excMod τ (𝓛.emb u Γ) (𝓛.emb u Z)) ≤ (1 - rk Z) * ε ∧
      (1 - rk Z) * (1 / 2 - ε) ≤ mean fun u => excMod (2 * τ) (𝓛.emb u Γ) (𝓛.emb u Z)

end RankTwoForms.Heights
