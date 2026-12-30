import Gln.GaussianModel.RankTwo.Heights.Defs

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter ValuedField

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {ι : Type} [Finite ι]

structure Sizes.Scalar (𝒮 : Sizes S j) (T : Set Site) (H : ℝ) (Z : E.Sub Unit) : Prop where
  countable : T.Countable
  on_sites : On T Z
  rk_lt : rk Z < 1
  costs : 𝒮.BothSizesLeCost ((1 - rk Z) * H) Z

def Sizes.Obeys (𝒮 : Sizes S j) (T : Set Site) (Z : E.Sub Unit) (M ε : ℝ) (Γ A : E.Sub ι) : Prop :=
  ∀ ⦃B h⦄, On Tᶜ B → 𝒮.Sized 1 h B → exc (Fun.const E Γ) (B ⊔ (Fun.const E Z).pow ι) ≤ (1 - rk Z) * (2 * exc (Fun.const E A) B + h / M + ε)

namespace Legs
variable (𝓛 : Legs S j) (Z : E.Sub Unit)

def MeanLe (f : MainLog → ℝ) (c : ℝ) : Prop := ∀ mean, IsUniform 𝓛.lo 𝓛.hi mean → mean f ≤ c

def embeddedLattice (Γ : E.Sub ι) (u : MainLog) : 𝓛.K.Mod ι := lat (𝓛.emb u Γ) ⊔ sub ((𝓛.emb u Z).pow ι)

structure Fills (δ η : ℝ) (Γ A : E.Sub ι) : Prop where
  generic : exc A (Γ ⊔ Z.pow ι) ≤ (1 - rk Z) * η
  mean {θ} : δ ≤ θ → 𝓛.MeanLe (fun u => len (lat (𝓛.emb u A)) (𝓛.embeddedLattice Z Γ u ⊔ ball θ)) ((1 - rk Z) * (η * θ))

structure IsPower (τ ε : ℝ) (Γ : E.Sub Unit) : Prop where
  le : 𝓛.MeanLe (fun u => len (lat (𝓛.emb u Γ)) (sub (𝓛.emb u Z) ⊔ ball τ)) ((1 - rk Z) * (ε * τ))
  ge {θ} : 0 ≤ θ → 𝓛.MeanLe (fun u => len (ball τ) (𝓛.embeddedLattice Z Γ u ⊔ ball θ)) ((1 - rk Z) * (ε * θ))

structure Sections (C : ℝ) : Prop where
  one_le : 1 ≤ C
  fills {ι : Type} [Finite ι] {N A : E.Sub ι} {U V : Set Site} {δ v M η ε : ℝ} : 𝓛.neutral N → A ≤ N → 𝓛.BothSizesLeCost (η * v) A →
    On U N → On U A → U ⊆ V → V.Countable → 0 < δ → δ ≤ v → v ≤ M → 0 < η → 0 < ε →
    ∃ T Z Γ, Disjoint V T ∧ 𝓛.Scalar T (C * (M * v / δ)) Z ∧ 𝓛.Sized 1 ((1 - rk Z) * (C * v)) (Fun.const E Z) ∧
      𝓛.neutral Γ ∧ Γ ≤ N ∧ On (U ∪ T) Γ ∧ 𝓛.Obeys T Z M ε Γ A ∧ 𝓛.Fills Z δ η Γ A
  power {V : Set Site} {τ ε : ℝ} : V.Countable → 0 < τ → 0 < ε →
    ∃ T Z Γ, Disjoint V T ∧ 𝓛.Scalar T (C * τ) Z ∧ 𝓛.neutral Γ ∧ On T Γ ∧ 𝓛.IsPower Z τ ε Γ

end Legs
end RankTwoForms.Heights
