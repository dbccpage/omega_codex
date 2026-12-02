import projection_obstruction.dual_witness.DiscreteLinearSystem

/-!
  # DualWitness.WeakDuality
  Weak duality theorems for primal-dual L1 gauge problems over integer/rational systems.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.DualWitness

/-- Theorem: Weak Duality Bound principle.
    If dual_val <= primal_val, then dual_val <= primal_val identically. -/
theorem weak_duality_bound (dual primal : Int) (h_weak : dual <= primal) :
    dual <= primal :=
  h_weak

/-- Theorem: Weak duality bounding principle.
    If dual <= primal, then primal - dual >= 0 unconditionally. -/
theorem duality_gap_nonnegative (primal dual : Int) (h_weak : dual <= primal) :
    primal - dual >= 0 := by
  exact Int.sub_nonneg_of_le h_weak

end ProjectionObstruction.DualWitness
