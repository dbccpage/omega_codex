import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs

noncomputable section

namespace SteinbergRankThree.Analysis.Rankin

open NumberField Filter MeasureTheory
open Automorphic.Fourth (totient)
open Complex (I)
open scoped Classical ENNReal

variable {F : Type} [Field F] [NumberField F]

structure Normal (ψ : Hecke F) : Prop where
  primitive : ψ.Primitive
  first : ψ.t Units.dirichletUnitTheorem.w₀ = 0
  parity (w) : ψ.n w = 0 ∨ ψ.n w = 1

def total (P : Hecke F → Prop) (f : Hecke F → ℝ → ℝ) : ℝ≥0∞ := ∑' ψ, if Normal ψ ∧ P ψ then ∫⁻ t, .ofReal (f ψ t) else 0

variable (F)

class HasMoments : Prop where
  large {S : Finset (Place F)} (A : Series S) : ∀ δ > (0 : ℝ), ∃ (C : ℝ) (N : ℕ), ∀ Q ≥ (1 : ℝ),
    total (·.𝔪.absNorm ≤ Q) (fun ψ t => ψ.𝔪.absNorm / totient ψ.𝔪 * ‖A.L ψ (1 / 2 + t * I)‖ ^ 2 / archSize ψ t ^ N) ≤
      .ofReal (C * Q ^ 2 * mass (Q ^ (3 / 2 + δ)) A.coeff)
  small {S : Finset (Place F)} (A : Series S) {θ τ C : ℝ} : 0 ≤ θ → (∀ Z ≥ 1, mass Z A.coeff ≤ C * Z ^ θ) → 3 / 2 * (1 + θ) < τ →
    total ⊤ (fun ψ t => ‖A.L ψ (1 / 2 + t * I)‖ ^ 2 / (ψ.𝔪.absNorm * archSize ψ t) ^ (1 + τ)) < ⊤

end SteinbergRankThree.Analysis.Rankin
