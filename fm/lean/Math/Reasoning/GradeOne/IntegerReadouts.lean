import LGGR.PrimitiveDifference

open OmegaCore

namespace Reasoning.GradeOne.IntegerReadouts

-- OWE-4678
theorem zero_residuals (a b c d : Int) :
    (interferencePrimitiveDifference a b c = 0 ↔ c = 0) ∧
    (productDefectPrimitiveDifference a b c d = 0 ↔ a*d = b*c) ∧
    (contextualityPrimitiveDifference a b = 0 ↔ a = b) ∧
    (cptpTraceNormPrimitiveDifference a b = 0 ↔ a = b) ∧
    (holonomyCurvaturePrimitiveDifference a b = 0 ↔ a = b) ∧
    (authorityNonPromotionPrimitiveDifference a b = 0 ↔ a = b) ∧
    (gellMannDecoherencePrimitiveDifference a b = 0 ↔ a = b) ∧
    (thresholdRepairCapacityPrimitiveDifference a b = 0 ↔ a = b) ∧
    (classicalLimitPrimitiveDifference a b = 0 ↔ a = b) := by
  refine ⟨?_, Int.sub_eq_zero, Int.sub_eq_zero, Int.sub_eq_zero, Int.sub_eq_zero,
    Int.sub_eq_zero, Int.sub_eq_zero, Int.sub_eq_zero, Int.sub_eq_zero⟩
  rw [interferencePrimitiveDifference_eq]

end Reasoning.GradeOne.IntegerReadouts
