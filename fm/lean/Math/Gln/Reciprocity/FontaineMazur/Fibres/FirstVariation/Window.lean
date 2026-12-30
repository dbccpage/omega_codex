import Gln.Reciprocity.FontaineMazur.Fibres.Jets

noncomputable section

open Set Real MetricLattice

namespace FontaineMazurTheory.Fibres

open Bundle

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S : Bundle Λ} {b θ Γ T : ℝ}

structure Window (J : Jets V S b θ Γ T) (x : ℝ) (n : ℕ) (s α : ℝ) where
  fine : (t : ℝ) → ℕ → K → S.Sub
  wide : (t : ℝ) → S.Sub
  jet_le : ∀ {t : ℝ}, 0 ≤ t → ∀ (k : ℕ) κ, J.jet t s (x + k * θ ^ 2) (θ ^ 2) κ ≤ fine t k κ
  twist_le : ∀ {t : ℝ}, 0 ≤ t → ∀ k < n, ∀ κ, J.twist (t + α) ≤ fine t k κ
  relVal_le : ∀ {t : ℝ}, 0 ≤ t → ∀ k κ, relVal (J.twist t) (fine t k κ) ≤ s * θ ^ 2 * (1 + θ) / Fintype.card K
  inf_le : ∀ {t : ℝ}, 0 ≤ t → J.twist t ⊓ (Finset.range n ×ˢ Finset.univ).inf (fun v => fine t v.1 v.2) ≤ wide t
  slopes_fine : ∀ {t}, t ∈ Icc 0 (1 - 6 * θ) → ∀ (k : ℕ) κ, SlopesLE Sub.deg (fine t k κ) (J.twist t)
    (b * ((1 - t + Γ * (s + θ)) * exp (x + k * θ ^ 2) + T) - t * J.weight)
  slopes_wide : ∀ {t}, t ∈ Icc 0 (1 - 6 * θ - α) → SlopesLE Sub.deg ⊥ (wide t)
    (-(t * J.weight) - (1 - θ) * (b * s * θ ^ 2) * ∑ k ∈ Finset.range n, exp (x + k * θ ^ 2))
  red_le : ∀ {t σ c r : ℝ} {p : ℕ}, t ∈ Icc 0 (1 - 6 * θ - α) → p.Prime → 0 ≤ σ → σ + θ ≤ 1 → r ∈ Icc 0 θ →
    (∀ v ∈ J.cells, 2 * θ ≤ |v - c|) → c + log p ∈ Icc (x + 3 * θ) (x + n * θ ^ 2 - 3 * θ) → ∀ g κ,
    (J.jet t σ c r κ ⊓ wide t).red (((s - 3 * θ) * (b * exp c)) • V p g) ≤
      (J.jet t (σ + θ) c r κ).red (((s - 3 * θ) * (b * exp c)) • V p g)

variable (V S) in
def HasWindows (C : ℕ) (γ : ℝ) : Prop :=
  ∀ ⦃b θ Γ s : ℝ⦄ ⦃n : ℕ⦄, 0 < b → 0 < θ → C * θ ≤ n * θ ^ 2 → C * (n * θ ^ 2) ≤ 1 → C * (γ - log θ) ≤ Γ →
    s ∈ Icc (3 * θ) 1 → ∀ x : ℝ, ∃ J : Jets V S b θ Γ 1, (∀ u ∈ J.cells, x - 1 ≤ u) ∧
      Nonempty (Window J x n s (C * s * (n * θ ^ 2)))

end FontaineMazurTheory.Fibres
