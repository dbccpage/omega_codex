import Gln.Results.Clauses.LFunctions.Growth.SelbergClassDefs

set_option autoImplicit false

open Complex Filter Asymptotics Topology
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Growth

def St_series : Prop := ∀ (d : ℕ) (β : Nat.Primes → Multiset ℂ), (∀ p, (β p).card ≤ d ∧ ∀ z ∈ β p, ‖z‖ ≤ 1) → ∃ a b : ℕ → ℂ,
  a 1 = 1 ∧ (∀ ε : ℝ, 0 < ε → a =O[atTop] fun n => (n : ℝ) ^ ε) ∧ (∀ n, ¬IsPrimePow n → b n = 0) ∧ (∀ n, ‖b n‖ ≤ d) ∧
  (∀ p : Nat.Primes, a p = (β p).sum ∧ b p = (β p).sum) ∧ ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ LSeriesSummable b s ∧ LSeries a s = exp (LSeries b s) ∧
    HasProd (fun p : Nat.Primes => (((β p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod)⁻¹) (LSeries a s)

def St_mertens : Prop := ∀ (b : ℕ → ℂ) (d : ℝ) (n : ℕ) (c : ℂ), (∀ n, ¬IsPrimePow n → b n = 0) → (∀ n, ‖b n‖ ≤ d) → c ≠ 0 →
  Tendsto (fun σ : ℝ => ((σ : ℂ) - 1) ^ n * exp (LSeries b σ)) (𝓝[>] 1) (𝓝 c) → ∀ b' : ℕ → ℂ, (∀ᶠ p : Nat.Primes in cofinite, b' p = b p) → MertensSum b' n

def St_lindelof : Prop := ∀ (L : ℂ → ℂ) (t M : ℝ), 0 < M → DifferentiableOn ℂ L {s | t < |s.im|} →
  (∀ a b : ℝ, ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → t < |s.im| → ‖L s‖ ≤ C * (1 + |s.im|) ^ N) →
  (∀ s : ℂ, 1 / 2 < s.re → t < |s.im| → L s ≠ 0) → (∀ s : ℂ, 2 ≤ s.re → M⁻¹ ≤ ‖L s‖ ∧ ‖L s‖ ≤ M) → Lindelof L

end MainClauses.ArithmeticGeometry.Growth
