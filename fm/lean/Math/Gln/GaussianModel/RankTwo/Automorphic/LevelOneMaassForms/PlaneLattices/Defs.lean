import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.PlaneLattices.LatticeSpace

noncomputable section
namespace Automorphic.Plain
open MeasureTheory
open scoped MatrixGroups

def turn {p : ℕ} : Option (Fin p) → SL(2, ℤ)
  | some b => upper (b : ℤ)
  | none => quarter

def neighbourLattice (p : ℕ) (Λ : Lat) (i : Option (Fin p)) : Lat := (basis Λ * ofInt (turn i) * dil p : G)

def hecke {E : Type*} [AddCommMonoid E] (p : ℕ) (φ : Lat → E) (Λ : Lat) : E := ∑ i, φ (neighbourLattice p Λ i)

structure Lipschitz (C : ℝ) (φ : Lat → ℝ) : Prop where
  abs_le (Λ) : |φ Λ| ≤ C
  sub_le (g : G) (Λ) : |φ (g • Λ) - φ Λ| ≤ C * move g

structure Form where
  f : Lat → ℝ
  a : ℕ → ℝ
  lipschitz : ∃ C, Lipschitz C f
  mean : ∫ Λ, f Λ = 0
  mean_sq : ∫ Λ, f Λ ^ 2 = 1
  eigen {p : ℕ} : p.Prime → ∀ Λ, hecke p f Λ = a p * √p * f Λ
  rotate (θ Λ) : f (rot θ • Λ) = f Λ
  cuspidal (g : G) : ∫ θ in (0 : ℝ)..1, f (g * lower θ : G) = 0

end Automorphic.Plain
