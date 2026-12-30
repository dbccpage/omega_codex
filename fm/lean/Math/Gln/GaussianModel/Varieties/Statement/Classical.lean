import Gln.GaussianModel.Cohomology.Weil.Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.FDeriv.Defs

namespace GaussianVarieties.Statement
open MvPolynomial

def Riemann (α : ℕ → Multiset ℂ) (N j r : ℕ) : Prop := ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | (j : ℝ) / 2 < s.re} ∧
  (∀ s : ℂ, (j : ℝ) / 2 < s.re → F s = 0 → s.re = (j + 1) / 2) ∧ ∀ s : ℂ, (j : ℝ) / 2 + 1 < s.re →
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => ((α p).map fun a => (1 - a * (p.1 : ℂ) ^ (-s))⁻¹).prod) (F s / (s - (j / 2 + 1)) ^ r)

def HasseWeil : Prop := ∀ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) ℤ)), GaussianCohomology.Weil.SmoothEquations (map (Int.castRingHom ℚ) '' S) c →
  ∃ (N : ℕ) (α : ℕ → ℕ → Multiset ℂ), (∀ j, ∃ r, Riemann (α j) N j r) ∧ ∀ p ≥ N, p.Prime → (∀ j, ∀ a ∈ α j p, ‖a‖ ^ 2 = p ^ j) ∧
    ∀ (K : Type) [Field K] [Finite K] (m : ℕ), Nat.card K = p ^ m →
      ({x : Projectivization K (Fin (d + c + 1) → K) | ∀ f ∈ S, aeval x.rep f = 0}.ncard : ℂ) =
        ∑ j ∈ .range (2 * d + 1), (-1) ^ j * ((α j p).map (· ^ m)).sum

end GaussianVarieties.Statement
