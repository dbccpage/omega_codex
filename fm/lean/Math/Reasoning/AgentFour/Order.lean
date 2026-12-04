import WitnessedDifference.ConstructiveRationalHost

namespace Reasoning.AgentFour.Order
open WitnessedDifference.FiniteHermitianization

theorem notLt {a b : Q} : (¬ a<b) ↔ b≤a := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Int.not_lt

theorem strict {a b : Q} (h : a≤b) (ne : a ≠ b) : a<b :=
  if lt : a<b then lt else False.elim (ne (Std.le_antisymm h (notLt.mp lt)))

theorem mulLe {a b c : Q} (ab : a≤b) (hc : 0≤c) : a*c ≤ b*c := by
  apply (Q.le_iff_sub_nonneg _ _).mpr
  have eq : b*c-a*c = (b-a)*c := by rat_ring
  exact eq.symm ▸ Q.mul_nonneg ((Q.le_iff_sub_nonneg a b).mp ab) hc

end Reasoning.AgentFour.Order
