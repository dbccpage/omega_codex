import AuthorityResidual
import ExceptionPipeline

namespace Reasoning.GradeOne.RefusalRoles

-- OWE-4574
theorem non_exact_residual_not_resolved_laws :
    (type_of% @_root_.RoleNonImpersonation.non_exact_residual_not_resolved) ∧
    (type_of% @_root_.RoleNonImpersonation.renamed_non_exact_as_resolved_contradiction) :=
  ⟨@_root_.RoleNonImpersonation.non_exact_residual_not_resolved,
   @_root_.RoleNonImpersonation.renamed_non_exact_as_resolved_contradiction⟩

-- OWE-4575
theorem authority_not_residual_laws :
    (type_of% @_root_.RoleNonImpersonation.authority_not_residual) ∧
    (type_of% @_root_.RoleNonImpersonation.authority_not_refusal) ∧
    (type_of% @_root_.RoleNonImpersonation.residual_not_refusal) :=
  ⟨@_root_.RoleNonImpersonation.authority_not_residual,
   @_root_.RoleNonImpersonation.authority_not_refusal,
   @_root_.RoleNonImpersonation.residual_not_refusal⟩

-- OWE-4576
theorem residual_output_not_auth_laws :
    (type_of% @_root_.RoleNonImpersonation.residual_output_not_auth) ∧
    (type_of% @_root_.RoleNonImpersonation.residual_open_not_auth) ∧
    (type_of% @_root_.RoleNonImpersonation.refusal_output_not_auth) ∧
    (type_of% @_root_.RoleNonImpersonation.budget_unknown_not_auth) :=
  ⟨@_root_.RoleNonImpersonation.residual_output_not_auth,
   @_root_.RoleNonImpersonation.residual_open_not_auth,
   @_root_.RoleNonImpersonation.refusal_output_not_auth,
   @_root_.RoleNonImpersonation.budget_unknown_not_auth⟩

-- OWE-4577
theorem unreplayed_token_invalid :
    (type_of% @_root_.RoleNonImpersonation.unreplayed_token_invalid) :=
  @_root_.RoleNonImpersonation.unreplayed_token_invalid

-- OWE-4578
theorem bindR_refusal_left_zero :
    (type_of% @_root_.RoleNonImpersonation.RefusalM.bindR_refusal_left_zero) :=
  @_root_.RoleNonImpersonation.RefusalM.bindR_refusal_left_zero

-- OWE-4579
theorem pipeline5_obstruction_refusal_propagates_laws :
    (type_of% @_root_.RoleNonImpersonation.RefusalM.pipeline5_obstruction_refusal_propagates) ∧
    (type_of% @_root_.RoleNonImpersonation.RefusalM.pipeline5_transport_refusal_propagates) ∧
    (type_of% @_root_.RoleNonImpersonation.RefusalM.pipeline5_descent_refusal_propagates) ∧
    (type_of% @_root_.RoleNonImpersonation.RefusalM.pipeline5_verify_refusal_propagates) ∧
    (type_of% @_root_.RoleNonImpersonation.RefusalM.pipeline5_terminal_refusal_propagates) :=
  ⟨@_root_.RoleNonImpersonation.RefusalM.pipeline5_obstruction_refusal_propagates,
   @_root_.RoleNonImpersonation.RefusalM.pipeline5_transport_refusal_propagates,
   @_root_.RoleNonImpersonation.RefusalM.pipeline5_descent_refusal_propagates,
   @_root_.RoleNonImpersonation.RefusalM.pipeline5_verify_refusal_propagates,
   @_root_.RoleNonImpersonation.RefusalM.pipeline5_terminal_refusal_propagates⟩

-- OWE-4580
theorem bind_pure_laws :
    (type_of% @_root_.RoleNonImpersonation.RefusalM.bind_pure) ∧
    (type_of% @_root_.RoleNonImpersonation.RefusalM.bind_right_id) ∧
    (type_of% @_root_.RoleNonImpersonation.RefusalM.bindR_assoc) :=
  ⟨@_root_.RoleNonImpersonation.RefusalM.bind_pure,
   @_root_.RoleNonImpersonation.RefusalM.bind_right_id,
   @_root_.RoleNonImpersonation.RefusalM.bindR_assoc⟩

end Reasoning.GradeOne.RefusalRoles
