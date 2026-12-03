import projection_obstruction.factorization.AuthorizationBoundary
import projection_obstruction.factorization.authorization_boundary.TwoMarkCoboundary

namespace ProjectionObstruction.Factorization.TwoMarkReport

open TwoMarkCoboundary

/-- The Boolean readout of the oriented edge 0 → 1 for the supplied map. -/
def edgeBit (i : Fin 4) : Bool :=
  decide (coboundary (applyMap i) 0 1 = 1)

/-- Forgetting the index leaves the same receipt for all four map choices. -/
theorem receipt_does_not_determine_edge :
    ¬ ∃ read : Receipt → Bool,
      FactorsThrough Pairing.receipt (fun p => edgeBit p.mapIndex) read := by
  apply no_report_decision
  exact ⟨pairing 0, pairing 1, rfl, by decide⟩

/-- Retaining the supplied index suffices on every pairing. -/
theorem index_determines_edge :
    FactorsThrough Pairing.mapIndex (fun p => edgeBit p.mapIndex) edgeBit :=
  fun _ => rfl

#print axioms receipt_does_not_determine_edge
#print axioms index_determines_edge

end ProjectionObstruction.Factorization.TwoMarkReport
