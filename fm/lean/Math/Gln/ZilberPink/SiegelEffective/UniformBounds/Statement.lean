import Gln.ZilberPink.SiegelEffective.Statement

set_option autoImplicit false
namespace SiegelEffective
open SiegelZilberPink

def UniformOptimalSubvarietyBound (g M : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) → ∀ V, Closed (forms Γ) V → ∀ δ, CutBy Set.univ M δ V →
    {W | Optimal (forms Γ) Γ V W}.Finite ∧ {W | Optimal (forms Γ) Γ V W}.ncard ≤ C δ ∧
      ∀ W, Optimal (forms Γ) Γ V W → DegSt Set.univ M (dim (forms Γ) W) (C δ) W

def EffectiveUniformOptimalBound : Prop := ∀ g M, 0 < M → lev g ∣ M → UniformOptimalSubvarietyBound g M fun δ => ack 8 (δ + M)

end SiegelEffective
