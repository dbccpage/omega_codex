import LiftPatchSemantics

namespace Reasoning.GradeOne.LiftPatches

-- OWE-4367
theorem applyLift_is_licensed_laws :
    (type_of% @_root_.PaperER007.applyLift_is_licensed) ∧
    (type_of% @_root_.PaperER007.applyLift_advances_level) ∧
    (type_of% @_root_.PaperER007.applyLift_strictly_decreases_budget) ∧
    (type_of% @_root_.PaperER007.applyLift_increases_declared_mass) :=
  ⟨@_root_.PaperER007.applyLift_is_licensed,
   @_root_.PaperER007.applyLift_advances_level,
   @_root_.PaperER007.applyLift_strictly_decreases_budget,
   @_root_.PaperER007.applyLift_increases_declared_mass⟩

end Reasoning.GradeOne.LiftPatches
