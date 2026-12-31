import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Pattern
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.InterpolationCost

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Set

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K]

structure Margin (B : ℝ) (β : Addr → ℝ) (w : ℝ) (M : Set (Mark F K)) (w' : ℝ) (M' : Set (Mark F K)) : Prop where
  probe : IsBoundedThickness β
  problem : IsProblem M
  problem' : IsProblem M'
  degree (v) : 0 < β v → jetCostInterpolationConst B * β v ≤ w ∧ w + jetCostInterpolationConst B * β v ≤ w'
  marks : ∀ ν ∈ M', ∃ μ ∈ M, μ.shift = ν.shift ∧ μ.sub ≤ ν.sub ∧
    ∀ u v v', 0 < ν.thick u → 0 < β v → 0 < β v' → ν.thick u + β v + β v' ≤ μ.thick (u + (v - v'))

structure Pattern.IsThin (p : Pattern K) (B ε : ℝ) (β : Addr → ℝ) : Prop where
  probe : IsBoundedThickness β
  degree (v) : 0 < β v → jetCostInterpolationConst B * β v ≤ min ε 1 * p.degree
  height (v) : 0 < β v → 4 * β v ≤ ε * p.height
  thick (a u v v') : 0 < β v → 0 < β v' → p.thick a u - ε / 2 ≤ max (p.thick a (u + (v - v'))) 0

abbrev Pattern.readingAtParameter [Complete K] (p : Pattern K) (𝒜 : Adic σ F K) (z ζ : Fin 3 → F) (τ : ℝ) (β : Addr → ℝ) (Y : K.Sub Unit) : ℝ :=
  reading 𝒜 z (p.degreeAt τ) (p.problem τ ζ) β Y

end SteinbergRankThree.Coordinates
