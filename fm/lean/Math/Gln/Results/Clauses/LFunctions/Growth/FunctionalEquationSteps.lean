import Gln.Results.Clauses.LFunctions.Growth.SelbergClassDefs
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.OrderOfGrowth

set_option autoImplicit false

open Complex Filter Asymptotics
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Growth

structure Data (μ : Multiset ℂ) (T : Multiset ℝ) (C : ℝ) (η : ℂ) (Λ f : ℂ → ℂ) : Prop where
  re : ∀ x ∈ μ, 0 ≤ x.re
  pos : 0 < C
  norm : ‖η‖ = 1
  entire : Differentiable ℂ f
  equation : ∀ s, Λ s = η * conj (Λ (1 - conj s))
  poly : RankinSelbergTheory.Poly f
  right : ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re → ‖f s‖ ≤ M * ‖(T.map fun τ : ℝ => s - 1 - τ * I).prod‖
  product : ∀ s, Λ s * (μ.map fun x => (Gammaℝ (s + x))⁻¹).prod = f s * (C : ℂ) ^ (s / 2) * (T.map fun τ : ℝ => s - τ * I).prod

def St_strips : Prop := ∀ μ T C η Λ f, Data μ T C η Λ f → OrderLeOne Λ ∧ OrderLeOne f ∧ (μ ≠ 0 → ∀ N : ℕ, BoundedInStrips fun s => s ^ N * Λ s)

def St_member : Prop := ∀ μ (m : ℕ) C η Λ f (a b : ℕ → ℂ) (d : ℝ), Data μ (Multiset.replicate m 0) C η Λ f → OrderLeOne f → (∀ s, Λ s = 0 → s.re = 1 / 2) →
  a 1 = 1 → (∀ ε : ℝ, 0 < ε → a =O[atTop] fun n => (n : ℝ) ^ ε) → (∀ n, ¬IsPrimePow n → b n = 0) → (∀ n, ‖b n‖ ≤ d) →
  (∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ LSeriesSummable b s ∧ LSeries a s = exp (LSeries b s) ∧ LSeries a s = f s / (s - 1) ^ m) →
  ∃ F : Selberg, F.a = a ∧ F.m = m ∧ F.entire = f ∧ F.gamma = μ.map (fun x => (1 / 2, x / 2)) ∧ F.degree = μ.card ∧ F.conductor = C ∧ F.RiemannHypothesis

end MainClauses.ArithmeticGeometry.Growth
