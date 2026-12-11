import ProjectionBounds
import po000_l001_projection_transfer
import po000_l001_replica_hierarchy
import po000_l002_affine_obstruction

/-!
# Projection obstruction paper proof owners

The paper deposit owns these proofs. This module exposes the finite-set
replica decomposition, algebraic affine obstruction, normed defect
transfer and uncertainty bounds through the Math bridge package.

AuthorityEffect: None.
-/

namespace ProjectionObstruction.PaperCore

export ReplicaHierarchy
  (ReplicaAdditive sum_singletons_of_replicaAdditive
    unweighted_sum_of_replicaAdditive_of_singleton_calibration)
export AffineObstruction
  (AffineMapData evalAffine nonconstant_jacobian_implies_non_affine)
export ProjectionTransfer (transfer transfer_of_lipschitz transfer_product_KPi_three)
export ProjectionBounds
  (uncertain_onset safe_horizon transported_jump_bound product_residual_uncertainty)

end ProjectionObstruction.PaperCore
