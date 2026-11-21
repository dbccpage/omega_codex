import C750Definitions
import C750Purity
import C750Reduction

namespace Reasoning.GradeOne.EntropyReduction

-- OWE-4403
theorem removable_singularity_zero :
    (type_of% @_root_.FiniteQm.C750.B01.removable_singularity_zero) :=
  @_root_.FiniteQm.C750.B01.removable_singularity_zero

-- OWE-4404
theorem gamma_nonvanishing_of_mixed_laws :
    (type_of% @_root_.FiniteQm.C750.B01.Purity.gamma_nonvanishing_of_mixed) ∧
    (type_of% @_root_.FiniteQm.C750.B01.Purity.mixed_entropy_is_transcendental) :=
  ⟨@_root_.FiniteQm.C750.B01.Purity.gamma_nonvanishing_of_mixed,
   @_root_.FiniteQm.C750.B01.Purity.mixed_entropy_is_transcendental⟩

-- OWE-4405
theorem reduction_theorem_vanishing_laws :
    (type_of% @_root_.FiniteQm.C750.B01.Reduction.reduction_theorem_vanishing) ∧
    (type_of% @_root_.FiniteQm.C750.B01.Reduction.reduction_theorem_nonvanishing) :=
  ⟨@_root_.FiniteQm.C750.B01.Reduction.reduction_theorem_vanishing,
   @_root_.FiniteQm.C750.B01.Reduction.reduction_theorem_nonvanishing⟩

end Reasoning.GradeOne.EntropyReduction
