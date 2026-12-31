import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.EulerFactors.Statement
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Weights.Statement

noncomputable section
namespace AutomorphicGLn.Statement
open NumberField Complex ComplexConjugate Filter MeasureTheory
open scoped ContDiff
export Weights.Statement (Place ResidueFieldSize)
export Cover.Statement (tensor)

variable (k : Type) [Field k] [NumberField k]

class IsImaginaryQuadratic : Prop where
  degree : Module.finrank ℚ k = 2
  complex : IsTotallyComplex k

abbrev Power := Place k × ℕ+

variable {k}

def size (n : Power k) : ℕ := ResidueFieldSize n.1 ^ (n.2 : ℕ)

def below (v : Place k) : ℕ := (ResidueFieldSize v).minFac

open Classical in
def bar (v : Place k) : Place k := if h : ∃ w : Place k, w ≠ v ∧ ResidueFieldSize w = ResidueFieldSize v then h.choose else v

def powerSums (α : Place k → Multiset ℂ) (n : Power k) : ℂ := ((α n.1).map (· ^ (n.2 : ℕ))).sum

def baseChange (S : Finset ℕ) (t : ℕ → Multiset ℂ) (n : Power k) : ℂ :=
  if below n.1 ∈ S then 0 else ((t (below n.1)).map (· ^ Nat.log (below n.1) (size n))).sum

def euler (M : Power k → ℂ) (s : ℂ) : ℂ := exp (∑' n, M n / ((n.2 : ℕ) * (size n : ℂ) ^ s))

structure IsCompleted (α : Place k → Multiset ℂ) (μ : Multiset ℂ) (f : ℕ) (Λ : ℂ → ℂ) : Prop where
  pos : 0 < f
  eq (s : ℂ) : 2 < s.re → Λ s = (f : ℂ) ^ (s / 2) * (μ.map fun m => Gammaℝ (s + m)).prod * euler (powerSums α) s
  meromorphic : Meromorphic Λ
  symm : ∃ ε : ℂ, Λ =ᶠ[codiscrete ℂ] fun s => ε * conj (Λ (1 - conj s))

structure HolomorphicContinuationBound (M : Power k → ℂ) (δ A c f C : ℝ) (L : ℂ → ℂ) : Prop where
  eq (s : ℂ) : 1 < s.re → L s = euler M s
  analytic : AnalyticOnNhd ℂ L {s | 1 / 2 - δ ≤ s.re}
  bound (s : ℂ) : 1 / 2 - δ ≤ s.re → ‖L s‖ ≤ c * f ^ A * (C + ‖s‖) ^ c

def phase (L : ℂ → ℂ) (t : ℝ) : ℝ := 2 * (logDeriv L (1 / 2 + t * I)).re

structure TwistFunctionalEquation (δ c : ℝ) (bad : Finset ℕ) (L : ℂ → ℂ) : Prop where
  symm (s : ℂ) : |s.re - 1 / 2| < δ → analyticOrderAt L (1 - conj s) = analyticOrderAt L s
  transform (φ : ℝ → ℂ) : ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ x ∈ tsupport φ, 1 / 2 < x ∧ ∀ p ∈ bad, p.Prime → ∀ j : ℕ, x ≠ j * Real.log p) →
    Integrable (fun t : ℝ => phase L t * ∫ x : ℝ, φ x * exp (t * x * I)) ∧
      ‖∫ t : ℝ, phase L t * ∫ x : ℝ, φ x * exp (t * x * I)‖ / (2 * Real.pi) ≤ c * ∫ x, ‖φ x‖

end AutomorphicGLn.Statement
