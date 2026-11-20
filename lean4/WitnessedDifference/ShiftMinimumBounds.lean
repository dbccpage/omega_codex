import WitnessedDifference.ShiftSumPhiOne

namespace WitnessedDifference.ShiftMinimumBounds

open PairExcessCost GaugeCostDistance ShiftSumPhiOne

/-- For either orientation of the upper triangle, the opposite residual
costs at most that residual plus the disagreement of the two observations. -/
theorem reverse_cost_le (G : St) (g : Nat → Int) :
    phi1 G.n (fun x y => -excess G y x) g ≤ phi1 G.n (excess G) g + twoWaySum G := by
  unfold phi1 twoWaySum
  rw [← upper_add]
  apply upper_mono
  intro x y _ _
  let a := excess G x y
  let b := excess G y x
  let d := g y - g x
  have h := Int.natAbs_add_le (a-d) (-(a+b))
  rw [Int.natAbs_neg] at h
  have eqn : a-d + -(a+b) = -b-d := by omega
  rw [eqn] at h
  exact h

/-- The least shared shift cost is bracketed by the two-way floor and
twice the oriented objective plus that floor, for *every* trial potential.
In particular the upper bound can use an optimal oriented potential. -/
theorem minimum_bounds (G : St) : ∃ g, (∀ h, shiftSum G g ≤ shiftSum G h) ∧
    loopSum G + twoWaySum G ≤ shiftSum G g ∧
    ∀ h, shiftSum G g ≤ loopSum G + twoWaySum G + 2 * phi1 G.n (excess G) h := by
  obtain ⟨g,hg⟩ := shiftSum_minimiser_exists G
  refine ⟨g,hg,shiftSum_ge_twoWay G g,fun h => Nat.le_trans (hg h) ?_⟩
  have hr := reverse_cost_le G h
  rw [shiftSum_doubled]
  omega

end WitnessedDifference.ShiftMinimumBounds
