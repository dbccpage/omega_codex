import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace GaussianFoundations.Points.Construction.Poincare
open MeasureTheory ComplexConjugate

abbrev Chern := Fin 2 × Fin 3 → ℝ

structure Params where
  (a A s b φ ℓ q₁ q₂ : ℝ)
  v : ℂ

def params (C φ : ℝ) (v : ℂ) (n : ℝ) : Params :=
  ⟨C * n ^ 2, 2 * C * n ^ 2, C * n ^ 2, 2 * C * n ^ 2, φ * n ^ 2, (⌈‖v‖⌉₊ + 2) ^ 2 * n ^ 2, ((⌈‖v‖⌉₊ + 2) ^ 2 - 1) * n ^ 2, n ^ 2, (n ^ 2 : ℝ) * v⟩

namespace Params
variable (t : Params) (m : ℝ)

def shift (g : Chern) : Params :=
  ⟨t.a + g (0, 0), t.A, t.s - g (0, 1), t.b, t.φ + g (0, 2) / m, t.ℓ, t.q₁ + g (1, 0), t.q₂ + g (1, 1), t.v + g (1, 2)⟩

def rank : ℝ := (t.ℓ - t.q₁) * t.q₂ + Complex.normSq t.v

def value (a₁ a₂ : ℂ) (η η' : ℝ) (c : ℝ × ℝ × ℂ) : ℝ :=
  -2 * t.s * t.A * t.ℓ * t.q₁ +
    t.rank * (-t.a * t.s - m * t.φ ^ 2 - (t.a * Complex.normSq a₂ - t.s * Complex.normSq a₁ - 2 * t.φ * (conj a₁ * a₂).re) * η') +
    (η * (t.a * (t.q₁ - t.ℓ) - t.s * t.q₂ + 2 * t.φ * t.v.re) + c.1 * t.q₂ + c.2.1 * (t.q₁ - t.ℓ) - (c.2.2 * t.v).re) / 2 - η ^ 2 / 4

end Params

def good {Ω : Type} (g : Ω → Chern) (η : Ω → ℝ) (ε : ℝ) (n : ℕ) : Set Ω := {ω | ‖g ω‖ ≤ ε * n ^ 2 ∧ η ω ≤ ε * n ^ 4}

structure Moments (ν ν₀ : Measure Chern) (D : ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  prob₀ : IsProbabilityMeasure ν₀
  memLp : MemLp id 2 ν
  memLp₀ : MemLp id 2 ν₀
  mean (p) : ∫ g, g p ∂ν = ∫ g, g p ∂ν₀
  second (p q) : ∫ g, g p * g q ∂ν = ∫ g, g p * g q ∂ν₀ + if p.1 ≠ q.1 ∧ p.2 = q.2 then if p.2 = 2 then D / 2 else D else 0

end GaussianFoundations.Points.Construction.Poincare
