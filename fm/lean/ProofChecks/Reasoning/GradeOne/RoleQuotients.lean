import QuotientBoundary
import RoleFailure

namespace Reasoning.GradeOne.RoleQuotients

-- OWE-4581
theorem payload_green_role_failure_red :
    (type_of% @_root_.RoleNonImpersonation.payload_green_role_failure_red) :=
  @_root_.RoleNonImpersonation.payload_green_role_failure_red

-- OWE-4582
theorem role_failure_not_factor_through_payload_quotient_laws :
    (type_of% @_root_.RoleNonImpersonation.role_failure_not_factor_through_payload_quotient) ∧
    (type_of% @_root_.RoleNonImpersonation.role_failure_no_quotient_factor) :=
  ⟨@_root_.RoleNonImpersonation.role_failure_not_factor_through_payload_quotient,
   @_root_.RoleNonImpersonation.role_failure_no_quotient_factor⟩

-- OWE-4583
theorem collapse_without_reintroduction_hits_named_failure_laws :
    (type_of% @_root_.RoleNonImpersonation.collapse_without_reintroduction_hits_named_failure) ∧
    (type_of% @_root_.RoleNonImpersonation.collapse_failure_identifies_removed_role) :=
  ⟨@_root_.RoleNonImpersonation.collapse_without_reintroduction_hits_named_failure,
   @_root_.RoleNonImpersonation.collapse_failure_identifies_removed_role⟩

-- OWE-4584
theorem missing_obligation_not_ready_laws :
    (type_of% @_root_.RoleNonImpersonation.missing_obligation_not_ready) ∧
    (type_of% @_root_.RoleNonImpersonation.missing_authority_not_ready) :=
  ⟨@_root_.RoleNonImpersonation.missing_obligation_not_ready,
   @_root_.RoleNonImpersonation.missing_authority_not_ready⟩

-- OWE-4585
theorem failureToRole_roleToFailure_laws :
    (type_of% @_root_.RoleNonImpersonation.failureToRole_roleToFailure) ∧
    (type_of% @_root_.RoleNonImpersonation.roleToFailure_failureToRole) ∧
    (type_of% @_root_.RoleNonImpersonation.roleToFailure_injective) :=
  ⟨@_root_.RoleNonImpersonation.failureToRole_roleToFailure,
   @_root_.RoleNonImpersonation.roleToFailure_failureToRole,
   @_root_.RoleNonImpersonation.roleToFailure_injective⟩

end Reasoning.GradeOne.RoleQuotients
