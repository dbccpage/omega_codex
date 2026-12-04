import FiniteBoundary

namespace Reasoning.GradeOne.BoundaryRoles

-- OWE-4672
theorem exact_closed_vanishes_laws :
    (type_of% @_root_.AnomalonBoundary.exact_closed_vanishes) ∧
    (type_of% @_root_.AnomalonBoundary.unclosed_is_active) ∧
    (type_of% @_root_.AnomalonBoundary.closed_nonexact_survives) ∧
    (type_of% @_root_.AnomalonBoundary.request_refusal) ∧
    (type_of% @_root_.AnomalonBoundary.request_lift) ∧
    (type_of% @_root_.AnomalonBoundary.request_restart) ∧
    (type_of% @_root_.AnomalonBoundary.authorize_positive) ∧
    (type_of% @_root_.AnomalonBoundary.authorize_zero) ∧
    (type_of% @_root_.AnomalonBoundary.anomalon_does_not_promote) ∧
    (type_of% @_root_.AnomalonBoundary.full_roles_complete) ∧
    (type_of% @_root_.AnomalonBoundary.broken_roles_incomplete) :=
  ⟨@_root_.AnomalonBoundary.exact_closed_vanishes,
   @_root_.AnomalonBoundary.unclosed_is_active,
   @_root_.AnomalonBoundary.closed_nonexact_survives,
   @_root_.AnomalonBoundary.request_refusal,
   @_root_.AnomalonBoundary.request_lift,
   @_root_.AnomalonBoundary.request_restart,
   @_root_.AnomalonBoundary.authorize_positive,
   @_root_.AnomalonBoundary.authorize_zero,
   @_root_.AnomalonBoundary.anomalon_does_not_promote,
   @_root_.AnomalonBoundary.full_roles_complete,
   @_root_.AnomalonBoundary.broken_roles_incomplete⟩

end Reasoning.GradeOne.BoundaryRoles
