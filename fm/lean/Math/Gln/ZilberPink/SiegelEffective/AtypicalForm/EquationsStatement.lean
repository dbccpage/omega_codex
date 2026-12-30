import Gln.ZilberPink.SiegelEffective.Statement

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.X
open SiegelZilberPink

def EffectiveCut : Prop := ∀ g M, 0 < M → lev g ∣ M → ∀ Γ : Subgroup (Sp g), (∀ γ : Sp g, Cong M γ.1 1 → γ ∈ Γ) →
  ∀ V, Closed (forms Γ) V → ∀ δ D K, IsFiniteOverPurelyTranscendental D K → CutBy K M δ V → ∀ W, Optimal (forms Γ) Γ V W →
    CutBy Set.univ M (powerTower 12 (SiegelTowerBound g M δ 1 * D + M ^ (2 * g) + M + 65536)) W

end SiegelEffective.X
