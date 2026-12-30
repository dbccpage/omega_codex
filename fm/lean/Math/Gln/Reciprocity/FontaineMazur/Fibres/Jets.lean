import Gln.Reciprocity.FontaineMazur.Ground.Bundle

noncomputable section

open Set Real MetricLattice

namespace FontaineMazurTheory.Fibres

open Bundle

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} (V : PlaceDepths P bad law) (S : Bundle Λ)

structure Jets (b θ Γ T : ℝ) where
  twist : ℝ → S.Sub
  jet : (t s u r : ℝ) → K → S.Sub
  weight : ℝ
  cells : Finset ℝ
  share : ℝ → ℝ
  share_nonneg : ∀ u ∈ cells, 0 ≤ share u
  sum_share : ∑ u ∈ cells, share u = 1
  val_twist : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → val (twist t) = 1 - t
  twist_anti : ∀ {t t' : ℝ}, 0 ≤ t → t ≤ t' → twist t' ≤ twist t
  jet_zero : ∀ t u r κ, jet t 0 u r κ = twist t
  jet_anti : ∀ {t s s' r : ℝ}, 0 ≤ t → 0 ≤ r → 0 ≤ s → s ≤ s' → ∀ u κ, jet t s' u r κ ≤ jet t s u r κ
  relVal_jet : ∀ {t s s' r : ℝ}, 0 ≤ t → 0 ≤ r → 0 ≤ s → s ≤ s' → ∀ u κ,
    relVal (jet t s u r κ) (jet t s' u r κ) ≤ (s' - s) * (2 * r + θ ^ 2) / Fintype.card K
  jet_eq_inf : ∀ {t s u r : ℝ}, 0 ≤ t → 0 ≤ s → r ∈ Icc 0 θ → (∀ v ∈ cells, 2 * θ ≤ |v - u|) →
    ∀ κ, jet t s u r κ = twist t ⊓ jet 0 s u r κ
  exists_parts : ∀ {t : ℝ}, 0 ≤ t → ∃ C : ℝ → K → S.Sub,
    (∀ u ∈ cells, ∀ κ, jet t θ u (θ ^ 2) κ ≤ C u κ ∧
      relVal (twist t) (C u κ) ≤ θ ^ 2 * share u / Fintype.card K) ∧
    twist t ⊓ (cells ×ˢ Finset.univ).inf (fun v => C v.1 v.2) ≤ twist (t + θ ^ 2)
  slopes_twist : ∀ {t}, t ∈ Icc 0 (1 - 6 * θ) → SlopesLE Sub.deg ⊥ (twist t) (-(t * weight))
  deg_twist : ∀ {t}, t ∈ Icc 0 (1 - 6 * θ) → -(t * weight) * (1 - t) - b * T ≤ (twist t).deg
  slopes_jet : ∀ {t s r}, t ∈ Icc 0 (1 - 6 * θ) → s ∈ Icc (0 : ℝ) 1 → r ∈ Icc 0 θ → ∀ u κ,
    SlopesLE Sub.deg (jet t s u r κ) (twist t) (b * ((1 - t + Γ * (s + θ)) * exp u + T) - t * weight)
  red_le : ∀ {t s σ u r v r' : ℝ} {p : ℕ} {j : ℤ}, t ∈ Icc 0 (1 - 6 * θ) → p.Prime → j ≠ 0 → 0 ≤ r →
    r' ≤ θ → |u + j * log p - v| + r + θ ^ 2 ≤ r' → 0 ≤ s → s + θ ≤ σ → σ ≤ 1 → ∀ g κ,
    (jet t σ v r' (g ^ j * κ)).red (((σ - s - θ) * (b * exp (min u (u + j * log p)))) • V p g) ≤
      (jet t s u r κ).red (((σ - s - θ) * (b * exp (min u (u + j * log p)))) • V p g)

structure HasJets (C : ℕ) (γ : ℝ) : Prop where
  near : ∀ {b θ Γ : ℝ}, 0 < b → 0 < θ → C * θ ≤ 1 → C * (γ - log θ) ≤ Γ → ∀ x : ℝ,
    ∃ J : Jets V S b θ Γ (exp x / θ ^ C), ∀ u ∈ J.cells, |u - x| ≤ 2 * θ
  far : ∀ {b θ Γ : ℝ}, 0 < b → 0 < θ → C * θ ≤ 1 → C * (γ - log θ) ≤ Γ → ∀ x : ℝ,
    ∃ J : Jets V S b θ Γ (exp x * θ ^ 30), (∀ u ∈ J.cells, exp x * θ ^ 20 ≤ exp u) ∧
      ∀ r ∈ Icc θ 1, r ≤ C * ∑ u ∈ J.cells with |u - x| ≤ r, J.share u

end FontaineMazurTheory.Fibres
