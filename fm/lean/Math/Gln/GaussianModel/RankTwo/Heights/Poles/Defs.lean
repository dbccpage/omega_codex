import Gln.GaussianModel.RankTwo.Heights.Frames.Defs

noncomputable section
namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

structure Presents (N B : E.Sub Unit) (A : (Fun E).Sub Unit) (ρ κ μ c η : ℝ) : Prop where
  le_hull : (μ - η) * κ * ρ ≤ rawHull (surface S j).const (μ * κ) (Fun.const E B) A
  hull_le : rawHull (surface S j).const (2 * μ * κ) (Fun.const E N) A ≤ (μ + η) * κ * ρ
  relations : ∃ R ≤ B, 𝓛.BothSizesLeCost (c * κ * ρ) R ∧ exc B R ≤ (μ + η) * κ * ρ ∧ exc (Fun.const E R) A ≤ η * ρ
  balanced : 𝓛.Likely η fun u => ∀ V, 𝓛.Values u A V →
    (μ - η) * κ * ρ ≤ 𝓛.Q.w.lenHull (μ * κ) (lat (𝓛.emb u B)) (vanish (lat (𝓛.emb u N)) V fun _ => η) / η

def HasPoles : Prop := ∃ C : ℕ, ∀ η ∈ Ioc (0 : ℝ) (1 / 2), ∀ b ∈ Icc 1 η⁻¹, ∀ (a : Fin 2 → ℝ) (k : Fin 2), a k ∈ Icc 1 (b ^ 2) → a k.rev ∈ Icc 1 b →
  let L := C * Real.log η⁻¹
  ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ δ' > 0, ∃ (s D : _) (N B : E.Sub Unit) (A : _), Plain η δ' a s ∧ (∀ m ∈ s, m.skew ≤ L) ∧
    Degrees S j (fun _ => η) D ∧ (∀ i, 𝓛.HasSize i (L * b ^ 2) (D * prod S j s)) ∧ sys (Fun.const E N) A = D * prod S j s ∧ 𝓛.neutral B ∧ B ≤ N ∧
    exc (Fun.const E B) A = exc (Fun.const E N) A ∧
    ∀ c t Z h, (∀ i, c i ∈ Icc 0 b) → Plain (η ^ C) δ c t → Degrees S j (fun _ => η ^ C) Z → (∀ i, 𝓛.HasSize i h (Z * prod S j t)) →
      ∀ᶠ p in 𝓛.late y z z, ∀ T N' A', On T N → On T B → On T A → On Tᶜ N' → On Tᶜ A' → sys (Fun.const E N') A' = p.1 * (Z * prod S j t) →
        𝓛.Presents (N ⊓ N') (B ⊓ N') (A ⊔ A') (exc (Fun.const E (N ⊓ N')) (A ⊔ A')) p.2 ((a 0 + c 0) * (a 1 + c 1)) (L * b ^ 3 * (b + h)) η

end RankTwoForms.Heights.Legs
