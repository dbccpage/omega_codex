import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs

noncomputable section

namespace SteinbergRankThree.Analysis

open NumberField Filter MeasureTheory ContDiff
open Complex (I)

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}

def transform (W : ℝ → ℂ) (ξ : ℝ) : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ x, W x * Complex.exp (ξ * x * I)

def Series.block (A : Series S) (W : ℝ → ℂ) (ψ : Hecke F) (t : ℝ) : ℂ :=
  ∑' 𝔫, A.coeff 𝔫 * W (Real.log 𝔫.absNorm) * ψ.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)

variable (F)

class HasFormula : Prop where
  out {S : Finset (Place F)} (A : Series S) {W : ℝ → ℂ} {ψ : Hecke F} (t : ℝ) : ψ.Primitive → ContDiff ℝ ∞ W → HasCompactSupport W →
    Integrable (fun ξ => transform W ξ * A.L ψ (1 / 2 + (t + ξ : ℝ) * I)) ∧
      A.block W ψ t = ∫ ξ, transform W ξ * A.L ψ (1 / 2 + (t + ξ : ℝ) * I)

class HasSingle : Prop where
  out {S : Finset (Place F)} (A : Series S) : ∀ δ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ψ : Hecke F, ψ.Primitive → ∀ T Z : ℝ,
    (ψ.𝔪.absNorm * archSize ψ T) ^ (3 / 2 + δ) ≤ Z →
      ∫ t in T..T + 1, ‖A.L ψ (1 / 2 + t * I)‖ ^ 2 ≤ C * (1 + ∫ t, Real.exp (-t ^ 2) * ‖poly Z A.coeff ψ (T + t)‖ ^ 2)

end SteinbergRankThree.Analysis
