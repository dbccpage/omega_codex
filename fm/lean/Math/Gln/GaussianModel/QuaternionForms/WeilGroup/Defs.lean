import Gln.GaussianModel.QuaternionForms.Ramification.Herbrand
import Gln.GaussianModel.QuaternionForms.Statement.WeilGroup
import Gln.GaussianModel.Foundations.CompactLieGroups.Basic

namespace QuaternionForms.Weil
open Subgroup Local GaussianFoundations.Lie Topology
variable {D : Type} [Group D] [TopologicalSpace D] (R : ℝ → Subgroup D)

def Stepanov (size : D → ℝ) : Prop := ∀ N : ℝ, 10 ^ 4 ≤ N →
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G], (Finite G → 3 * N / 2 < Nat.card G) →
    ∃ ε > 0, ∀ J ≤ R 0, IsOpen (J : Set D) → ∀ χ : J →* G, Continuous χ → ∀ θ ∈ normalizer (J : Set D), size θ = N →
      (∀ a b : J, b = θ * a * θ⁻¹ → χ b = χ a) → ∀ r ≥ 1, ((up R J r).subgroupOf J).map χ = ⊤ → ¬(up R J (r + ε)).subgroupOf J ≤ χ.ker

def Square : Prop := ∀ n : ℕ, ∃ C : ℝ, ∀ s₀ : ℝ, ∃ n₀ : ℕ, ∀ H A J W : Subgroup D, IsOpen (H : Set D) → H ≤ A → A ≤ J → J ≤ R 0 →
  J ≤ normalizer (H : Set D) → J ≤ normalizer (A : Set D) → A ≤ normalizer (W : Set D) → H.relIndex J ≤ n → Below (up R J) H s₀ →
    (∀ a ∈ A, Centralises a A H) → n₀ ≤ W.relIndex A → ∀ b ≥ (n₀ : ℝ), OneBreak (up R A) W b →
      ∀ s ≥ 1, Below (up R A) H s → ∀ l ≥ 1, ∀ τ ∈ up R J l, Centralises τ (up R A (max (s - l) 0 + C)) H

variable (D) in
def Balanced : Prop := ∀ V ∈ 𝓝 (1 : D), ∀ᶠ a in 𝓝 (1 : D), ∀ g : D, g * a * g⁻¹ ∈ V

structure Over {p : ℕ} [Fact p.Prime] (q : D →* WeilGroup p) : Prop where
  filt : IsFiltration R
  balanced : Balanced D
  cont : Continuous q
  onto : Function.Surjective q
  ker : q.ker ≤ R 0
  map (s) : (R s).map q = WeilGroup.ramificationGroup p s
  stepanov : Stepanov R fun θ => p ^ WeilGroup.deg (q θ)
  square : Square R

end QuaternionForms.Weil
