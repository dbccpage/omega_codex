import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.FundamentalDomain
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.StandardCharacter

noncomputable section
namespace Automorphic.Tate
open NumberField GaussianFoundations.Ideles
open MeasureTheory hiding integral
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι]

structure Rapid (Φ : (ι → Adele F) → ℂ) : Prop where
  continuous : Continuous Φ
  support : ∃ N : ℕ, N ≠ 0 ∧ ∀ y, Φ y ≠ 0 → ∀ i, N * y i ∈ integral F
  decay (k : ℕ) : ∃ C, ∀ y, (1 + ‖fun i => arch (y i)‖) ^ k * ‖Φ y‖ ≤ C

def transform (Φ : (ι → Adele F) → ℂ) (ξ : ι → Adele F) : ℂ := ∫ y, Φ y * psi (-(ξ ⬝ᵥ y))

structure Bruhat (Φ : (ι → Adele F) → ℂ) : Prop extends Rapid Φ where
  dual : Rapid (transform Φ)

def transform₁ (Φ : Adele F → ℂ) (ξ : Adele F) : ℂ := ∫ x, Φ x * psi (-(ξ * x))

def Bruhat₁ (Φ : Adele F → ℂ) : Prop := Bruhat fun y : Unit → Adele F => Φ (y ())

def symplectic (Φ : (Fin 2 → Adele F) → ℂ) (y : Fin 2 → Adele F) : ℂ := ∫ x, Φ x * psi (x 0 * y 1 - x 1 * y 0)

def envelope (N k : ℕ) (x : Adele F) : ℝ := if N * x ∈ integral F then ((1 + ‖arch x‖) ^ k)⁻¹ else 0

end Automorphic.Tate
