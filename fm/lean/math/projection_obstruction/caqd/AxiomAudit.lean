import projection_obstruction.caqd.ShortTimeRate

-- Core Duhamel bounds
#print axioms ProjectionObstruction.CAQD.abs_stepPairing_le_sumAbs
#print axioms ProjectionObstruction.CAQD.single_step_holder_bound
#print axioms ProjectionObstruction.CAQD.sumAbsPairing_le_bound
#print axioms ProjectionObstruction.CAQD.duhamel_observable_bound

-- Local edge decomposition and margin honesty
#print axioms ProjectionObstruction.CAQD.trajectory_residual_le_edge_sum
#print axioms ProjectionObstruction.CAQD.certificate_honesty
#print axioms ProjectionObstruction.CAQD.margin_nonnegative

-- Tolerance satisfaction and refinement monotonicity
#print axioms ProjectionObstruction.CAQD.certified_tolerance_satisfaction
#print axioms ProjectionObstruction.CAQD.refinement_monotonicity

-- Short-time rate consistency
#print axioms ProjectionObstruction.CAQD.single_step_rate
#print axioms ProjectionObstruction.CAQD.leading_linear_rate_matches_defect_sum
