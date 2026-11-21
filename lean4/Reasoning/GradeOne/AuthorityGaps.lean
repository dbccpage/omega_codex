import AuthorityGap

namespace Reasoning.GradeOne.AuthorityGaps

-- OWE-4586
theorem backlog_positive_laws :
    (type_of% @_root_.backlog_positive) ∧
    (type_of% @_root_.verified_share) :=
  ⟨@_root_.backlog_positive,
   @_root_.verified_share⟩

-- OWE-4587
theorem missing_descent_is_refuted_laws :
    (type_of% @_root_.missing_descent_is_refuted) ∧
    (type_of% @_root_.nonzero_residual_is_refuted) ∧
    (type_of% @_root_.scoped_residual_is_outside_this_rule) :=
  ⟨@_root_.missing_descent_is_refuted,
   @_root_.nonzero_residual_is_refuted,
   @_root_.scoped_residual_is_outside_this_rule⟩

-- OWE-4588
theorem global_evaluation_does_not_factor :
    (type_of% @_root_.global_evaluation_does_not_factor) :=
  @_root_.global_evaluation_does_not_factor

-- OWE-4589
theorem hidden_bit_counts_laws :
    (type_of% @_root_.hidden_bit_counts) ∧
    (type_of% @_root_.hidden_bit_half) ∧
    (type_of% @_root_.local_green_does_not_imply_global) :=
  ⟨@_root_.hidden_bit_counts,
   @_root_.hidden_bit_half,
   @_root_.local_green_does_not_imply_global⟩

-- OWE-4590
theorem unconditional_red_ratio_laws :
    (type_of% @_root_.unconditional_red_ratio) ∧
    (type_of% @_root_.restricted_acceptance_zero_defect) :=
  ⟨@_root_.unconditional_red_ratio,
   @_root_.restricted_acceptance_zero_defect⟩

end Reasoning.GradeOne.AuthorityGaps
