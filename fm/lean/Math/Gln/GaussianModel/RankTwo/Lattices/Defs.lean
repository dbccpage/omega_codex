import Gln.GaussianModel.RankTwo.Lattices.SpaceOfLattices

noncomputable section
namespace RankTwoForms.Lattices
open MeasureTheory
open scoped MatrixGroups

def turn {p : ℕ} : Option (Fin p) → IntMat
  | some b => .upper (b : FldInt)
  | none => .fricke

def neighbourLattice₂ (p : RayPrime) (Λ : Lat) (i : Option (Fin p)) : Lat := (basis Λ * ofInt (turn i) * hop p.leg : G)

def hecke {E : Type*} [AddCommMonoid E] (p : RayPrime) (φ : Lat → E) (Λ : Lat) : E := ∑ i, φ (neighbourLattice₂ p Λ i)

structure Lipschitz (C : ℝ) (φ : Lat → ℝ) : Prop where
  abs_le (Λ) : |φ Λ| ≤ C
  sub_le (g : G) (Λ) : |φ (g • Λ) - φ Λ| ≤ C * move g

structure Form where
  f : Lat → ℝ
  a : RayPrime → ℝ
  lipschitz : ∃ C, Lipschitz C f
  mean : ∫ Λ, f Λ = 0
  mean_sq : ∫ Λ, f Λ ^ 2 = 1
  eigen (p : RayPrime) (Λ) : hecke p f Λ = a p * √p.1 * f Λ

end RankTwoForms.Lattices
