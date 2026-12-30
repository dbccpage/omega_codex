import Mathlib

set_option autoImplicit false

open Complex Filter Asymptotics
open scoped ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry

def BoundedInStrips (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ K

def Lindelof (L : ℂ → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ K t : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re → t ≤ |s.im| → ‖L s‖ ≤ K * |s.im| ^ ε

def MertensSum (c : ℕ → ℂ) (n : ℕ) : Prop :=
  (fun x : ℕ => ∑ p ∈ Finset.Iic x with p.Prime, c p / p - n * (Real.log (Real.log x) : ℝ)) =O[atTop] fun _ => (1 : ℝ)

structure Selberg where
  a : ℕ → ℂ
  m : ℕ
  entire : ℂ → ℂ
  Q : ℝ
  gamma : Multiset (ℝ × ℂ)
  ω : ℂ
  one : a 1 = 1
  series : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ entire s = (s - 1) ^ m * LSeries a s
  continuation : Differentiable ℂ entire ∧ ∃ ρ K : ℝ, 0 < ρ ∧ ∀ s, ‖entire s‖ ≤ K * Real.exp (‖s‖ ^ ρ)
  data : 0 < Q ∧ ‖ω‖ = 1 ∧ ∀ g ∈ gamma, 0 < g.1 ∧ 0 ≤ g.2.re
  equation : ∀ Φ : ℂ → ℂ, (∀ s, Φ s = (Q : ℂ) ^ s * (gamma.map fun g => Gamma (g.1 * s + g.2)).prod * (entire s / (s - 1) ^ m)) →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → Φ s = ω * conj (Φ (1 - conj s))
  ramanujan : ∀ ε : ℝ, 0 < ε → a =O[atTop] fun n => (n : ℝ) ^ ε
  euler : ∃ (b : ℕ → ℂ) (θ : ℝ), θ < 1 / 2 ∧ (∀ n, ¬IsPrimePow n → b n = 0) ∧ (b =O[atTop] fun n => (n : ℝ) ^ θ) ∧
    ∀ s : ℂ, 1 < s.re → LSeriesSummable b s ∧ LSeries a s = exp (LSeries b s)

namespace Selberg
variable (F : Selberg)
def degree : ℝ := 2 * (F.gamma.map Prod.fst).sum
def conductor : ℝ := (2 * Real.pi) ^ F.degree * F.Q ^ 2 * (F.gamma.map fun g => g.1 ^ (2 * g.1)).prod
def RiemannHypothesis : Prop := ∀ s, F.entire s = 0 → s.re = 1 / 2 ∨ ∃ g ∈ F.gamma, ∃ n : ℕ, g.1 * s + g.2 = -n
end Selberg

end MainClauses.ArithmeticGeometry
