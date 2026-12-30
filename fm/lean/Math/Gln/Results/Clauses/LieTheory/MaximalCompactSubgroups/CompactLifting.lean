import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.SquareZeroLifting

set_option autoImplicit false

open Matrix

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact

theorem st_lift : St_Zar → St_Compact → St_Lift := by
  intro hZ hK n _ _ H C e hH he hC hs
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hcl : IsClosed (H : Set (GL n ℂ)) := by
    rw [← Set.Subset.antisymm hH (subset_zariskiClosureGL _)]; exact hZ.isClosed _
  refine SquareZeroLifting.lift (J := SquareZeroLifting.corner e) (SquareZeroLifting.isSq_corner he.1 fun c hc => ?_) (fun g g' t => hZ.line H g g' t hH) hcl
    (fun c hc => ?_) (fun f hf => hK.mean f hf)
  · obtain ⟨h, -, e'⟩ := hs c hc
    rw [e']; exact SquareZeroLifting.comm_diag he.1 _
  · obtain ⟨h, hh, e'⟩ := hs c hc
    exact ⟨h, hh, by rw [e']; exact SquareZeroLifting.sub_diag he.1 (he.2 h hh)⟩

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact
