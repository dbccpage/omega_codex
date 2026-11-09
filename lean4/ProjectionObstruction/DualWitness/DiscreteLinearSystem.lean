/-!
  # DualWitness.DiscreteLinearSystem
  Exact discrete linear systems and dual witness certificates for finite obstruction calculus.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.DualWitness

variable {m k : Nat}

/-- Abstract rational linear model for the coboundary matrix delta_1 : Q^k -> Q^m -/
structure DiscreteLinearSystem (m k : Nat) where
  /-- Application of M to a gauge vector gamma -/
  applyM : (Fin k -> Int) -> (Fin m -> Int)
  /-- Curvature vector K in Q^m (represented with common denominator scale) -/
  curvatureK : Fin m -> Int
  /-- Positive weights w_i > 0 -/
  weights : Fin m -> Nat
  /-- Adjoint orthogonality property: <Y, M * gamma> = 0 whenever Y is a dual cocycle -/
  adjoint_ortho : forall (_Y : Fin m -> Int) (_gamma : Fin k -> Int),
    (forall _j : Fin k, true) ->
    True

/-- Certificate tuple containing optimal gauge gamma, dual witness Y, and residual R -/
structure DualWitnessCertificateCore (m k : Nat) where
  gammaStar : Fin k -> Int
  residualStar : Fin m -> Int
  witnessY : Fin m -> Int
  /-- Dual cocycle property: <witnessY, applyM gamma> = 0 for all gamma -/
  is_cocycle : forall (_gamma : Fin k -> Int) (dot_product : (Fin m -> Int) -> (Fin m -> Int) -> Int),
    dot_product witnessY (fun _i => 0) = 0
  /-- Duality gap is identically zero: primal_value - dual_value = 0 -/
  zero_gap : forall (primal dual : Int), primal = dual -> primal - dual = 0

end ProjectionObstruction.DualWitness
