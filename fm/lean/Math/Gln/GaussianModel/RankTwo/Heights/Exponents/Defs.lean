import Gln.GaussianModel.RankTwo.Heights.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.ExponentDistribution

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter ValuedField Points MeasureTheory

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}

structure Sizes.Section (𝒮 : Sizes S j) where
  (N g : E.Sub Unit)
  A : (Fun E).Sub Unit
  source : 𝒮.neutral N
  neutral : 𝒮.neutral g
  le : g ≤ N
  pos : 0 < rk g
  rank : rk g = exc (Fun.const E N) A

namespace Sizes.Section
variable {𝒮 : Sizes S j} (σ : 𝒮.Section)

def sys : Sys (Fun E) := Maass.sys (Fun.const E σ.N) σ.A

structure HasShape (b H r ζ : ℝ) : Prop where
  size (i) : 𝒮.HasSize i H σ.sys
  factors : ∃ (δ : ℝ) (n : ℕ) (Z O : _), δ ∈ Set.Ioc 0 ζ ∧ n * δ ≤ b ∧ IsScalar Z ∧ σ.sys = prod S j (blocks δ r n n) * Z * O ∧
    ∀ i, 𝒮.HasSize i H Z ∧ 𝒮.HasSize i ζ O ∧ ∀ Λ, ((surface S j).height i).tilt O Λ ≤ ζ

def HasExponent (ℋ : Huge S j) (u : MainLog) (e : Lattices.Lat → ℝ) (η : ℝ) : Prop := ∀ B, ℋ.Values u σ.A B →
  let F z := expProb (lat (ℋ.emb u σ.N) ⊔ sub (B z)) (lat (ℋ.emb u σ.g))
  1 - η ≤ ℋ.Q.w fun z => F z (e (ℋ.Q.plane z) + η) - F z (e (ℋ.Q.plane z) - η)

def Separates (ℋ : Huge S j) (u : MainLog) (U : Set Lattices.Lat) (θ η ζ : ℝ) : Prop := ∀ B, ℋ.Values u σ.A B →
  let val z := len (lat (ℋ.emb u σ.g)) (twist θ (lat (ℋ.emb u σ.N)) ⊔ sub (B z)) / rk σ.g
  (ℋ.Q.w.restrict (ℋ.Q.plane ⁻¹' U) fun z => θ - val z) ≤ η ∧ ℋ.Q.w.restrict (ℋ.Q.plane ⁻¹' Uᶜ) val ≤ ζ

end Sizes.Section

def Huge.Even (ℋ : Huge S j) : Prop := ∀ u (A : (Fun E).Sub Unit) B, ℋ.Values u A B → ∀ Γ, ∀ θ > 0, ∀ ε > 0,
  ∃ φ : Lattices.Lat → ℝ, Measurable φ ∧ Bdd φ ∧ (ℋ.Q.w fun z => |excMod θ Γ (B z) - φ (ℋ.Q.plane z)|) ≤ ε

namespace Legs
variable (𝓛 : Legs S j)

def Seeded (V : Set Lattices.Lat) (ε : ℝ) (G : Set MainLog) : Prop :=
  ∃ (s : Multiset Member) (C : ℝ), ∀ t > 0, ∃ A J, sys ⊤ A = prod S j (s.map (· * .of t t)) ∧ 𝓛.BothSizesLeCost (C * t) J ∧
    ∀ u ∈ G, ∀ B, 𝓛.Values u A B → (𝓛.Q.w fun z => |2 ^ s.card * excMod t (𝓛.emb u J) (B z) - V.indicator 1 (𝓛.Q.plane z)|) ≤ ε

structure HasSeeds : Prop where
  even : 𝓛.Even
  seeded {V ε} : MeasurableSet V → 0 < ε → ∀ u, ∃ G ∈ nhds u, 𝓛.Seeded V ε G

def HasExponents : Prop := ∀ ⦃φ : Lattices.Lat → ℝ⦄ ⦃R ε : ℝ⦄, Measurable φ → (∀ Λ, |φ Λ| < R) → ∫ Λ, φ Λ = 0 → 0 < ε →
  ∀ᶠ ℓ : ℝ in nhdsWithin 0 (.Ioi 0), ∃ C : ℝ, ∀ (d : ℕ) ⦃κ : ℝ⦄, 0 < κ → ∀ᶠ b : ℝ in atTop, ∀ r ∈ Set.Icc b (b ^ d), ∀ ζ > 0, ∀ v,
    ∃ (σ : 𝓛.Section) (Φ : Finset (SimpleFunc Lattices.Lat ℝ)), σ.HasShape (C * b) (b ^ (1 + κ)) r ζ ∧
      (∀ φ' ∈ Φ, (∀ Λ, |φ' Λ| ≤ 2 * R) ∧ ∫ Λ, φ' Λ = 0 ∧ ∫ Λ, (φ' Λ - φ Λ) ^ 2 ≤ ε) ∧
      𝓛.Likely (ε * ℓ ^ (datum.d + 1)) fun u => ‖u - v‖ ≤ ℓ → ∃ k ∈ Set.Icc 0 (2 * R * b), ∃ φ' ∈ Φ, σ.HasExponent 𝓛.toHuge u (fun Λ => k + b * φ' Λ) ζ

def HasSeparatingSections : Prop := ∀ ⦃V ε G⦄, MeasurableSet V → 0 < ε → 𝓛.Seeded V ε G → ∃ C : ℕ,
  ∀ d : ℕ, ∀ᶠ H : ℝ in atTop, ∀ r ∈ Set.Icc (H ^ (C * (d + 1))) H.exp, ∀ ζ > 0, ∃ (σ τ : 𝓛.Section) (𝒰 : Finset (Set Lattices.Lat)),
    σ.HasShape (H ^ C) (H ^ (C * (d + 1))) r ζ ∧ τ.HasShape (H ^ C) (H ^ (C * (d + 1))) r ζ ∧
      (∀ U ∈ 𝒰, MeasurableSet U ∧ volume.real (symmDiff U V) ≤ 9 * ε) ∧ 𝓛.Likely H⁻¹ fun u => u ∈ G → ∃ U ∈ 𝒰,
        σ.Separates 𝓛.toHuge u U H H⁻¹ (H ^ d)⁻¹ ∧ τ.Separates 𝓛.toHuge u Uᶜ H H⁻¹ (H ^ d)⁻¹

end Legs
end RankTwoForms.Heights
