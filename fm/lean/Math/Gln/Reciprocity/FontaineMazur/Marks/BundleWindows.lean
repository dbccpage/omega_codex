import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.Height

open Real Filter
open scoped NNReal

namespace FontaineMazurTheory.Windows

variable {Λ : DepthSpace} {E : Bundle Λ} {K : Type} [Group K]

structure IsFamily (P : ℕ → Λ) (V : ℕ → K → Λ) (s : Finset ℕ) (x : ℝ → K → RealFiltration E.Sub) : Prop where
  distinct : ∃ R > (0 : ℝ≥0), ∀ u σ τ, σ ≠ τ → 1 ≤ dist ((x u σ).truncate R) ((x u τ).truncate R)
  continuous : ∀ ε > (0 : ℝ), ∃ θ > 0, ∀ u v τ, |u - v| ≤ θ → dist (x u τ) (x v τ) ≤ ε
  height : ∀ ε > (0 : ℝ), ∃ C, ∀ u τ, ∃ y, dist y (x u τ) ≤ ε ∧ HtLE y (C * exp u)
  apart : ∀ p ∈ s, ∀ u σ τ, σ ≠ τ → ∀ a b, ∀ t ≥ (0 : ℝ), contact (t • P p) ((x u σ).step a) ((x u τ).step b) = 0
  fermat : ∀ ε > (0 : ℝ), ∃ N, ∀ p, p ∈ s ∨ N ≤ p → ∀ g u τ,
    defect (exp u • V p g) (x (u + log p) (g * τ)) (x u τ) ≤ ε * size (exp u • V p g)

end FontaineMazurTheory.Windows
