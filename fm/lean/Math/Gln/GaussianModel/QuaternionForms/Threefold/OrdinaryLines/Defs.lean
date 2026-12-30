import Gln.GaussianModel.QuaternionForms.Walls.Defs

namespace QuaternionForms.Threefold
open scoped Polynomial

variable {B R ι : Type} [NRing B] [NRing R] [Fintype ι]

def IsOrdinary (Z : Variety B R ι) (i : ι) : Prop :=
  ∃ x : R, (∀ g : 𝔖, g • x = x) ∧ Z.act x = .X i ∧ Z.Param i 1 x ∧ ∀ n ξ, Z.Param i n ξ → ∃ p : ℤ[X], p.aeval x = ξ

end QuaternionForms.Threefold
