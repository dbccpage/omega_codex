import Gln.GaussianModel.TensorProducts.Base.Fibres
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real

def plateau (a b δ σ : ℝ) : ℝ := smoothTransition ((σ - a) / δ + 1) - smoothTransition ((σ - b) / δ)

variable {I P : Type} {n : I → ℕ} [Factors I n P]

def tauFunctional (ψ : ℝ → ℝ) (p : P) : ℝ := ∑' σ, tau p σ * ψ σ

def strip (ρ α : ℝ) : P → ℝ := tauFunctional (plateau (α - ρ) (α + ρ) ρ)

def near (ρ α : ℝ) : Set P := {p | ∃ σ, |σ - α| ≤ ρ ∧ tau p σ ≠ 0}

open Classical in
def spot (α : ℝ) (p : P) : ℝ := if h : ∃ σ, |σ - α| < 1 / 4 ∧ tau p σ ≠ 0 then h.choose else α

def ceiling (L : ℝ) : P → ℝ := tauFunctional (plateau (-L) L 1)

def baseUpperBound (L : ℝ) (p : P) : ℝ := if z' p = 0 then ceiling L p else majorant p

def curve (q : ℕ) (c : ℝ) (p : P) : ℝ := min (zp q p) (zp' q p / c)

def deep (S : Finset ℕ) (ω : ℝ) (B : P → ℝ) (p : P) : ℝ := max (B p - ω * zs S p) 0

end GaussianTensorProducts
