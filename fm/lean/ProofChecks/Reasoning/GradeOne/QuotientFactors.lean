import LGGR.PrimitiveDifference

namespace Reasoning.GradeOne.QuotientFactors

-- OWE-4288
theorem boolAllZeroNonconstant_no_factorization_laws :
    (type_of% @_root_.OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_no_factorization) ∧
    (type_of% @_root_.OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_no_invariant_factorization) ∧
    (type_of% @_root_.OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_not_deltaCongruent) ∧
    (type_of% @_root_.OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_classifier_not_invariantCongruent) :=
  ⟨@_root_.OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_no_factorization,
   @_root_.OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_no_invariant_factorization,
   @_root_.OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_not_deltaCongruent,
   @_root_.OmegaCore.PrimitiveDifference.boolAllZeroNonconstant_classifier_not_invariantCongruent⟩

-- OWE-4289
theorem deltaFactorMod_exists_of_setoid_imp_laws :
    (type_of% @_root_.OmegaCore.PrimitiveDifference.deltaFactorMod_exists_of_setoid_imp) ∧
    (type_of% @_root_.OmegaCore.PrimitiveDifference.invariantFactorMod_exists_of_setoid_imp) :=
  ⟨@_root_.OmegaCore.PrimitiveDifference.deltaFactorMod_exists_of_setoid_imp,
   @_root_.OmegaCore.PrimitiveDifference.invariantFactorMod_exists_of_setoid_imp⟩

-- OWE-4290
theorem deltaFactor_unique :
    (type_of% @_root_.OmegaCore.PrimitiveDifference.deltaFactor_unique) :=
  @_root_.OmegaCore.PrimitiveDifference.deltaFactor_unique

-- OWE-4291
theorem localGreenGlobalRed_pair_witness_and_obstruction :
    (type_of% @_root_.OmegaCore.PrimitiveDifference.localGreenGlobalRed_pair_witness_and_obstruction) :=
  @_root_.OmegaCore.PrimitiveDifference.localGreenGlobalRed_pair_witness_and_obstruction

end Reasoning.GradeOne.QuotientFactors
