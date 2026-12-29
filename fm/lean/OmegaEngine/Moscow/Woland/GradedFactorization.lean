import Aleph.«0.0.0.0.4.FiberObstruction»
/-! Honest depth-indexed factorization certificates. W-RUN does not execute this certificate. -/

set_option autoImplicit false
namespace OmegaEngine.Moscow.Woland

universe u v w

abbrev Depth := Nat

structure DepthReport (X : Type u) (R : Type v) where
  report : Aleph.Report.Report X R
  depth : Depth

structure DepthCert (X : Type u) (R : Type v) (Q : Type w) where
  base : DepthReport X R
  need : Aleph.Report.Demand X Q
  a : X
  b : X
  obstructs : Aleph.Obstruction.O base.report need a b

theorem depthCert_blocks_factors {X : Type u} {R : Type v} {Q : Type w}
    (c : DepthCert X R Q) : ¬ Aleph.Obstruction.Factors c.base.report c.need :=
  Aleph.Obstruction.O_blocks_factors c.base.report c.need c.obstructs

theorem depthReport_depth_add (π : DepthReport X R) :
    (DepthReport.mk π.report (π.depth + 1)).depth = π.depth + 1 := rfl

end OmegaEngine.Moscow.Woland
