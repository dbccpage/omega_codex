import Gln.ZilberPink.SiegelEffective.Statement

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.X
open SiegelZilberPink
variable {g : ℕ}

def FewAt (Γ : Subgroup (Sp g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (S V : Set (Pt g)) : Prop :=
  ∃ 𝒬 : Set (Set (Pt g)), 𝒬.Finite ∧ (𝒬.ncard : ℝ) ≤ ω ∧
    (∀ Q ∈ 𝒬, Atypical (forms Γ) Γ S V Q ∧ DegSt K M (dim (forms Γ) Q) ω Q ∧
      ∃ T, IsLeast {T | Special Γ T ∧ Q ⊆ T} T ∧ HasComplexityLE Γ ω' T) ∧
    ∀ W, Atypical (forms Γ) Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def BoundAt (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) → ∀ S V, Special Γ S → Closed (forms Γ) V → V ⊆ S →
    ∀ δ D e K, 0 < e → IsFiniteOverPurelyTranscendental D K → CutBy K M δ V →
      FewAt Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) S V

def EffectiveAt : Prop := ∀ g M, 0 < M → lev g ∣ M → BoundAt g M (SiegelTowerBound g M) (kap M)

end SiegelEffective.X
