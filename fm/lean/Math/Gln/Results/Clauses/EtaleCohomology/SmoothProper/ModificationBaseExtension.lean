import Gln.Results.Clauses.EtaleCohomology.SmoothProper.DirectSummandSteps
import Gln.Results.Clauses.EtaleCohomology.Mixed.BaseChange

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MainClauses.ArithmeticGeometry.Mixed MainClauses.ArithmeticGeometry.Mixed.MixedBaseChange

namespace MainClauses.ArithmeticGeometry.Proper

theorem extend : St_Extend := by
  intro K Ω _ _ _ _ X Y f d π W h
  refine ⟨_, isRelProj_of_isPullback_field f _ (.of_hasPullback _ _) (isPullback_fst_bcMap f _ π) h.1, isIso_restrict_of_isPullback (isPullback_fst_bcMap f _ π) W h.2.1,
    isSmall_baseChange f _ d h.2.2.1, ?_⟩
  rw [bc_snd, ← Scheme.Hom.comp_preimage, ← (isPullback_fst_bcMap f _ π).w]
  exact isSmall_baseChange (π ≫ f) _ d h.2.2.2

end MainClauses.ArithmeticGeometry.Proper
