import WitnessedDifference.CycleL1Minimum

namespace Reasoning.DirectedTriangleRepair
open WitnessedDifference.CycleL1Minimum

def claims := pot [1, 1, 1]
def repaired := pot [1, 1, -2]

private theorem lower (c u : Nat → Int) :
    1 * WitnessedDifference.Obstruction.qabs (hol 3 c) ≤ cost 3 wCut c u := by
  apply cycle_lower_bound 3 wCut c 1 (by decide) _ u
  intro e he
  have : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  rcases this with h | h | h <;> subst e <;> decide

theorem triangle_minima :
    hol 3 claims = 3 ∧ hol 3 repaired = 0 ∧
    (∀ u, 3 ≤ cost 3 wCut claims u) ∧ cost 3 wCut claims (pot [0,-2,-1]) = 3 ∧
    (∀ u, 0 ≤ cost 3 wCut repaired u) ∧ cost 3 wCut repaired (pot [0,1,2]) = 0 := by
  exact ⟨by decide, by decide, lower claims, by decide, lower repaired, by decide⟩

theorem cut_and_nearest :
    (List.range 3).map (cobd 3 (pot [0,1,2])) = [1,1,-2] ∧
    cost 3 wCut claims (pot [0,1,2]) = 6 ∧
    (List.range 3).map (cobd 3 (pot [0,-2,-1])) = [-2,1,1] ∧
    (∀ u, cost 3 wCut claims u = 3 →
      claims 0 - cobd 3 u 0 = 3 ∧ claims 1 = cobd 3 u 1 ∧ claims 2 = cobd 3 u 2) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro u hu
  have h := cycle_unique_residual 3 wCut claims 0 (by decide) (by decide)
    (fun e he hne => by
      have : e = 1 ∨ e = 2 := by omega
      rcases this with h | h <;> subst e <;> decide) u (by rw [hu]; decide)
  have h1 := h.1 1 (by decide) (by decide)
  have h2 := h.1 2 (by decide) (by decide)
  exact ⟨h.2.trans (by decide), by omega, by omega⟩

end Reasoning.DirectedTriangleRepair
