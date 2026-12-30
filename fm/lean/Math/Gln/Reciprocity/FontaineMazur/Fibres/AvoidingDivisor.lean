import Gln.Reciprocity.FontaineMazur.Fibres.Defs
import Gln.Reciprocity.FontaineMazur.Fibres.Jets
import Gln.Reciprocity.FontaineMazur.Ground.Tensor

noncomputable section

open Finset Real RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.Fibres

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} {V : PlaceDepths P bad law} {S W Q : Bundle Λ} {b θ Γ T : ℝ}

def gridMean (θ : ℝ) (centres : Finset ℝ) (z : Marking K W) : ℝ :=
  θ * ∑ c ∈ centres, 𝔼 κ, (z c κ).mean

structure Setup (J : Jets V S b θ Γ T) (z : Marking K W) (centres : Finset ℝ) (x₀ : ℝ) : Prop where
  dim_curve : S.dim = 1
  dim_eq : W.dim = 1
  scale_pos : 0 < b
  pos : 0 < θ
  two_le : 2 ≤ Γ
  small : Γ * θ ≤ 1 / 100
  nonneg : 0 ≤ T
  le_zero : ∀ u κ, z u κ ≤ const 0
  const_le : ∀ u κ, const (-Γ⁻¹) ≤ z u κ
  htLE : ∀ u κ, HtLE (z u κ) b
  exists_centre : ∀ u, z u ≠ 0 → ∃ c ∈ centres, |u - c| ≤ θ / 2 ∧ z u = z c
  centre_nonpos : ∀ c ∈ centres, c ≤ 0
  card_le : θ * #centres ≤ Γ
  avoids : ∀ c ∈ centres, ∀ v ∈ J.cells, 2 * θ ≤ |v - c|
  far : (T + 1) / θ ^ 9 ≤ exp x₀
  weight_le : ∀ x ≥ x₀, ∑ p ∈ marked z x, log p / p ≤ Γ
  mean_le : ∀ x ≥ x₀, 𝔼 κ, (eta V b z x κ).mean ≤ gridMean θ centres z + Γ * θ

end FontaineMazurTheory.Fibres
