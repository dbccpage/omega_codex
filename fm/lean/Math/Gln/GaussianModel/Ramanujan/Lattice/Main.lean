import Gln.GaussianModel.Ramanujan.Lattice.Quotient
import Gln.GaussianModel.Ramanujan.Lattice.Charts
import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.Main

namespace RamanujanBound

open scoped MatrixGroups

theorem exists_smallLattice (F : Local) (n : ℕ) : ∃ Γ : Subgroup SL(n, F.K), Γ.FG ∧ (∀ γ ∈ Γ, ∀ i j, IsAlgebraic ℤ (γ i j)) ∧ IsSmallLattice Γ :=
  let ⟨Γ, f, a, c, s⟩ := exists_cocompact F.p F.O F.K n 4; ⟨Γ, f, a, c, s⟩

end RamanujanBound
