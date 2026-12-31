import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.ParameterChoice

noncomputable section

open MeasureTheory Set Real Filter

namespace FontaineMazurTheory.Local.Principle

open Registers

theorem two_variables : ∃ C : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    [Registers G] {T : Sites K Λ} {𝒱 : Set T.Place} {ε M δ δ' : ℝ} {g₀ g₁ : Gauge K} {J₀ J₁ : Subgroup K}
    {x₀ z₀ x₁ z₁ : Pt K} {A₀ A₁ : Type} [Finite A₀] [Nonempty A₀] [Finite A₁] [Nonempty A₁]
    {y₀ : Pt K → Point G A₀} {y₁ : Pt K → Point G A₁},
    MeasurableSet 𝒱 → 0 < volume.real 𝒱 → 0 < δ → δ ≤ δ' →
    IsAnalytic T g₀ ε M (fun x => (y₀ x).filt) → IsMove T g₀ 𝒱 J₀ x₀ z₀ ((ε / M) ^ C) δ δ' →
    IsAnalytic T g₁ ε M (fun x => (y₁ x).filt) → IsMove T g₁ 𝒱 J₁ x₁ z₁ ((ε / M) ^ C) δ δ' →
    ∀ᶠ l : ℝ in atTop, ∀ u : Point G (A₀ × A₁), ∃ j₀ ∈ J₀, ∃ j₁ ∈ J₁, ∃ k₀ ∈ J₀, ∃ k₁ ∈ J₁,
      (G.pairingAt ((exp l * δ') • T.depth 𝒱)).pair u ((y₀ (⟨l, j₀⟩ * z₀)).sum (y₁ (⟨l, j₁⟩ * z₁))) ≤
      (G.pairingAt ((exp l * δ) • T.depth 𝒱)).pair u ((y₀ (⟨l, k₀⟩ * x₀)).sum (y₁ (⟨l, k₁⟩ * x₁))) +
        C * ε * ‖u‖ := by
  obtain ⟨C, bridges, large⟩ := (eventually_bridges.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (960 : ℝ))).exists
  refine ⟨C, fun m pos δ0 le a₀ m₀ a₁ m₁ => ?_⟩
  filter_upwards [bridges ⟨m, pos⟩ δ0 le a₀ m₀, bridges ⟨m, pos⟩ δ0 le a₁ m₁] with l b₀ b₁ u
  obtain ⟨-, ⟨-, ⟨j₀, hj₀, rfl⟩, -, ⟨j₁, hj₁, rfl⟩, rfl⟩, -, ⟨-, ⟨k₀, hk₀, rfl⟩, -, ⟨k₁, hk₁, rfl⟩, rfl⟩, h⟩ :=
    (b₀.points.pointSum b₁.points.moves).exists_pair_le u
  exact ⟨j₀, hj₀, j₁, hj₁, k₀, hk₀, k₁, hk₁, h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by nlinarith [a₀.isRegular.pos]) dist_nonneg))⟩

theorem three_variables : ∃ C : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ}
    [Registers G] {T : Sites K Λ} {𝒱 : Set T.Place} {ε M δ δ' : ℝ} {g₀ g₁ g₂ : Gauge K} {J₀ J₁ J₂ : Subgroup K}
    {x₀ z₀ x₁ z₁ x₂ z₂ : Pt K} {A₀ A₁ A₂ : Type} [Finite A₀] [Nonempty A₀] [Finite A₁] [Nonempty A₁] [Finite A₂]
    [Nonempty A₂] {y₀ : Pt K → Point G A₀} {y₁ : Pt K → Point G A₁} {y₂ : Pt K → Point G A₂},
    MeasurableSet 𝒱 → 0 < volume.real 𝒱 → 0 < δ → δ ≤ δ' →
    IsAnalytic T g₀ ε M (fun x => (y₀ x).filt) → IsMove T g₀ 𝒱 J₀ x₀ z₀ ((ε / M) ^ C) δ δ' →
    IsAnalytic T g₁ ε M (fun x => (y₁ x).filt) → IsMove T g₁ 𝒱 J₁ x₁ z₁ ((ε / M) ^ C) δ δ' →
    IsAnalytic T g₂ ε M (fun x => (y₂ x).filt) → IsMove T g₂ 𝒱 J₂ x₂ z₂ ((ε / M) ^ C) δ δ' →
    ∀ᶠ l : ℝ in atTop, ∀ u : Point G (A₀ × A₁ × A₂),
      ∃ j₀ ∈ J₀, ∃ j₁ ∈ J₁, ∃ j₂ ∈ J₂, ∃ k₀ ∈ J₀, ∃ k₁ ∈ J₁, ∃ k₂ ∈ J₂,
      (G.pairingAt ((exp l * δ') • T.depth 𝒱)).pair u
        ((y₀ (⟨l, j₀⟩ * z₀)).sum ((y₁ (⟨l, j₁⟩ * z₁)).sum (y₂ (⟨l, j₂⟩ * z₂)))) ≤
      (G.pairingAt ((exp l * δ) • T.depth 𝒱)).pair u
        ((y₀ (⟨l, k₀⟩ * x₀)).sum ((y₁ (⟨l, k₁⟩ * x₁)).sum (y₂ (⟨l, k₂⟩ * x₂)))) + C * ε * ‖u‖ := by
  obtain ⟨C, bridges, large⟩ := (eventually_bridges.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (1440 : ℝ))).exists
  refine ⟨C, fun m pos δ0 le a₀ m₀ a₁ m₁ a₂ m₂ => ?_⟩
  filter_upwards [bridges ⟨m, pos⟩ δ0 le a₀ m₀, bridges ⟨m, pos⟩ δ0 le a₁ m₁, bridges ⟨m, pos⟩ δ0 le a₂ m₂] with l b₀ b₁ b₂ u
  obtain ⟨-, ⟨-, ⟨j₀, hj₀, rfl⟩, -, ⟨-, ⟨j₁, hj₁, rfl⟩, -, ⟨j₂, hj₂, rfl⟩, rfl⟩, rfl⟩,
    -, ⟨-, ⟨k₀, hk₀, rfl⟩, -, ⟨-, ⟨k₁, hk₁, rfl⟩, -, ⟨k₂, hk₂, rfl⟩, rfl⟩, rfl⟩, h⟩ :=
    (b₀.points.pointSum (b₁.points.pointSum b₂.points.moves)).exists_pair_le u
  exact ⟨j₀, hj₀, j₁, hj₁, j₂, hj₂, k₀, hk₀, k₁, hk₁, k₂, hk₂, h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by nlinarith [a₀.isRegular.pos]) dist_nonneg))⟩

end FontaineMazurTheory.Local.Principle
