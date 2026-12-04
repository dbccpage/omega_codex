import LGGR.PrimitiveDifference

namespace Reasoning.GradeOne.IntegerDifferences

-- OWE-4677
theorem diff_self_laws :
    (type_of% @_root_.PrimitiveDifference.diff_self) ∧
    (type_of% @_root_.PrimitiveDifference.same_iff_eq) ∧
    (type_of% @_root_.PrimitiveDifference.diff_antisymm) ∧
    (type_of% @_root_.PrimitiveDifference.diff_cocycle) :=
  ⟨@_root_.PrimitiveDifference.diff_self,
   @_root_.PrimitiveDifference.same_iff_eq,
   @_root_.PrimitiveDifference.diff_antisymm,
   @_root_.PrimitiveDifference.diff_cocycle⟩

-- OWE-4679
theorem localGreenGlobalRed_context_obstruction_of_witness :
    (type_of% @_root_.OmegaCore.PrimitiveDifference.localGreenGlobalRed_context_obstruction_of_witness) :=
  @_root_.OmegaCore.PrimitiveDifference.localGreenGlobalRed_context_obstruction_of_witness

end Reasoning.GradeOne.IntegerDifferences
