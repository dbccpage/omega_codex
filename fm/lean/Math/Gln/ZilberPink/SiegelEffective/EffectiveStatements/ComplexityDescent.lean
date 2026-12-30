import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.MumfordTateComplexity.DescentStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def G6n : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ SiegelEffective.E 13 R₀ ∧
  ∀ (𝔩 : Lie g) τ, Nor 𝔩 τ →
  (∀ N, Reduced c τ → Den (st 𝔩) N → MumfordTateComplexity.Small (st 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → MumfordTateComplexity.Small (st 𝔩) X → ∃ N : ℕ, Den (st 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def G8n : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ SiegelEffective.E 14 R₀ ∧
  ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), Reduced c τ → Hull 𝔩 τ →
  Den (st 𝔩) N → N ≤ X → MumfordTateComplexity.Small (MumfordTateComplexity.RationalEndomorphisms (-cx τ)) X → ∃ N', HasDerivedComplexity τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def EffectiveReducedPairBound : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ SiegelEffective.E 12 R₀ ∧
  ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : Sp g) D v, Reduced c τ → Nor 𝔫 τ →
  Nor 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ ws 𝔫 τ → Reduced c (act γ.1 τ') → IsProj 𝔷 D v →
  ∀ a b i j, |((γ.1 * app v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def T3n : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ SiegelEffective.E 15 R₀ ∧
  ∀ (τ : Pt g) (X Y : ℕ), Reduced c τ → ∃ S : Finset (Pt g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : Sp g), Tight 𝔫 τ → Den (st 𝔫) X → τ' ∈ ws 𝔫 τ → Pin 𝔫 t τ' →
    |(t * t).trace| ≤ Y → Reduced c (act γ.1 τ') → act γ.1 τ' ∈ S
def T4n : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∀ R₀ : ℕ, SiegelEffective.Big R₀ → M ≤ R₀ → M ^ (2 * g) ≤ R₀ → ∃ C : ℕ, C ≤ SiegelEffective.E 1 R₀ ∧
  ∀ (τ : Pt g) (k : Fld) (S : Finset (Pt g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, Fix k σ → ∃ (τ' : Pt g) (u : _) (γ : Sp g), Mark σ τ τ' u ∧ act γ.1 τ' ∈ S) →
  ∃ k₁, ThetaPointInField M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def T6n : Prop := ∀ g, ∀ R₀ : ℕ, SiegelEffective.Big R₀ → g ≤ R₀ → ∃ κ : ℕ, κ ≤ SiegelEffective.E 16 R₀ ∧
  ∀ (𝔫 : Lie g) τ τ₁ X N₁, Nor 𝔫 τ → 𝔫 ≤ mt τ → τ₁ ∈ ws 𝔫 τ → Den (st 𝔫) X →
  HasDerivedComplexity τ₁ N₁ → ∃ N, HasDerivedComplexity τ N ∧ N ≤ (X + N₁ + 2) ^ κ

end SiegelZilberPink.MumfordTateComplexityBound
