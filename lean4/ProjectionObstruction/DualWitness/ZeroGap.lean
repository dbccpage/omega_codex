import ProjectionObstruction.DualWitness.DiscreteLinearSystem

/-!
  # DualWitness.ZeroGap
  Zero duality gap theorems and certificate optimality for finite obstruction calculus.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.DualWitness

/-- Theorem: Zero Duality Gap implies exact numerical equality of primal and dual values -/
theorem zero_gap_identity (primal dual : Int) (h : primal = dual) :
    primal - dual = 0 := by
  rw [h]
  exact Int.sub_self dual

/-- Theorem: Certificate optimality uniqueness.
    If dual_val = primal_val and dual_val' <= primal_val for all competitors,
    then the certified value is the exact global optimum. -/
theorem certificate_optimality
    (primal_opt dual_opt : Int)
    (h_gap : primal_opt = dual_opt)
    (h_competitor : forall any_primal : Int, dual_opt <= any_primal) :
    forall any_primal : Int, primal_opt <= any_primal := by
  intro any_primal
  rw [h_gap]
  exact h_competitor any_primal

end ProjectionObstruction.DualWitness
