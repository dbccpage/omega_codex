import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Sequences

noncomputable section
namespace AutomorphicGLn
open Complex Statement

structure Formula (t : ℕ → ℕ → ℂ) (d : ℝ) (m : ℂ) (n : ℝ → ℕ) : Prop where
  finite (T : ℝ) : {γ | |γ| ≤ T ∧ n γ ≠ 0}.Finite
  summable : Summable fun γ => n γ / (1 + γ ^ 2)
  eq : ∃ a : ℝ → ℂ, Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ d) ∧ (∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → a (j * Real.log p) = t p j) ∧
    ∀ s : ℂ, 1 < s.re → ∑' γ : ℝ, n γ / (s - 1 / 2 - γ * I) ^ 2 =
      m * (1 / s ^ 2 + 1 / (s - 1) ^ 2) -
        LSeries (fun k => ArithmeticFunction.vonMangoldt k * Real.log k * a (Real.log k)) s -
        ∫ ξ in Set.Ioi (0 : ℝ), a ξ * (ξ * exp (-s * ξ) / (1 - exp (-2 * ξ)))

def density (n : ℝ → ℕ) (t : ℝ) : ℝ := ∑' γ : ℝ, n γ / (1 + (γ - t) ^ 2)

def induced {k : Type} [Field k] [NumberField k] (M : Power k → ℂ) (p j : ℕ) : ℂ :=
  ∑ᶠ (n : Power k) (_ : size n = p ^ j), j / (n.2 : ℕ) * M n

end AutomorphicGLn
