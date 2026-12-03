import projection_obstruction.higher_cell.Core
import projection_obstruction.higher_cell.Theorem41Idempotence
import projection_obstruction.higher_cell.Theorem42Isolation

/-!
  # HigherCell.AxiomAudit — Axiom and Sorry Totality Audit
  Audits the seven named conditional abstract projector declarations below.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.HigherCell

-- Theorem 4.1 Axiom Audits
#print axioms theorem41_marginal_preservation
#print axioms theorem41_idempotence
#print axioms theorem41_normal_annihilates_tangent

-- Theorem 4.2 Axiom Audits
#print axioms theorem42_P_sigma_one_local
#print axioms theorem42_one_local_isolation
#print axioms theorem42_tangent_isolation
#print axioms theorem42_tangent_fixed

end ProjectionObstruction.HigherCell
