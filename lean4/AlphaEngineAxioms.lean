/-
AlphaEngineAxioms: axiom report root for the AlphaEngine Lean modules.

AuthorityEffect: None. Originally moved by ANOM-INT-050 in dbccpage/anomalon from
omega_engine_ppo/architecture_review/099_project_anomalon/000_the_alpha_engine_replayable_harness/lean4
(at 5b2555d81) and migrated to omega_codex from anomalon@98fca6ef5e.
`AlphaEngine.Grades`, `AlphaEngine.Kernel`, `AlphaEngine.Phases`, and `AlphaEngine.Branch`
remain byte copies of that 5b2555d81 source tree. `AlphaEngine.Lift` is adapted from that
5b2555d81 source to align `IndOf` with GF(2) occurrence-count parity, prove installed-boundary
∂² = 0 compatibility, and add the duplicate-cell regression suite. This root adds `#print axioms`
lines for those adapted `AlphaEngine.Lift` theorems while keeping the original report lines for
the `AlphaEngine` namespace only; the `BoundedAgency` and `VerticalIntegration` roots stay behind.
-/
import AlphaEngine.Grades
import AlphaEngine.Kernel
import AlphaEngine.Phases
import AlphaEngine.Branch
import AlphaEngine.Lift

#print axioms AlphaEngine.Branch.selected_sub_ties
#print axioms AlphaEngine.Branch.fabricated_never_selected
#print axioms AlphaEngine.Branch.branch_record_grade
#print axioms AlphaEngine.Branch.branch_cannot_support_derivation
#print axioms AlphaEngine.Branch.recordChoice_leaves_regime
#print axioms AlphaEngine.Lift.attach_bd_self
#print axioms AlphaEngine.Lift.omega_is_boundary_after_attach
#print axioms AlphaEngine.Lift.attach_bd_other
#print axioms AlphaEngine.Lift.bsum_attach_of_not_mem
#print axioms AlphaEngine.Lift.d2_zero_new_cell
#print axioms AlphaEngine.Lift.bdOf_eq_of_indOf_eq
#print axioms AlphaEngine.Lift.bdOf_reduceSupport
#print axioms AlphaEngine.Lift.d2_zero_new_cell_any_rep
#print axioms AlphaEngine.Lift.d2_zero_new_cell_reduced
#print axioms AlphaEngine.Lift.dupRegression_cycle
#print axioms AlphaEngine.Lift.dupRegression_attached_empty
#print axioms AlphaEngine.Lift.dupRegression_d2_zero
#print axioms AlphaEngine.Lift.dupRegression_naive_mem_fails
#print axioms AlphaEngine.Lift.replay_single
#print axioms AlphaEngine.Lift.replay_nil
#print axioms AlphaEngine.Grades.representation_cannot_support_derivation
#print axioms AlphaEngine.Grades.derivation_supports_representation
#print axioms AlphaEngine.Grades.equal_grade_supports
#print axioms AlphaEngine.Grades.supports_iff_rank_le
#print axioms AlphaEngine.Grades.supports_trans
#print axioms AlphaEngine.Kernel.supply_no_op
#print axioms AlphaEngine.Kernel.replay_nil
#print axioms AlphaEngine.Kernel.replay_supply_nil
#print axioms AlphaEngine.Kernel.admitDatum_mem
#print axioms AlphaEngine.Kernel.admitDatum_already_admitted
#print axioms AlphaEngine.Kernel.admitForm_zero
#print axioms AlphaEngine.Kernel.admitInst_unknown
#print axioms AlphaEngine.Kernel.admitInst_unknown_on_empty
#print axioms AlphaEngine.Kernel.admitInst_arity_mismatch
#print axioms AlphaEngine.Kernel.admitInst_args_oob
#print axioms AlphaEngine.Kernel.admitRuleAll_unknown
#print axioms AlphaEngine.Kernel.admitRuleAll_unknown_on_empty
#print axioms AlphaEngine.Kernel.impose_not_lt
#print axioms AlphaEngine.Kernel.impose_not_strict
#print axioms AlphaEngine.Kernel.impose_j_not_lt
#print axioms AlphaEngine.Kernel.impose_oob_on_empty
#print axioms AlphaEngine.Kernel.replay_cons
#print axioms AlphaEngine.Kernel.replay_singleton
#print axioms AlphaEngine.Kernel.replay_two
#print axioms AlphaEngine.Kernel.replay_short_two_data
#print axioms AlphaEngine.Kernel.replay_readmit_short
#print axioms AlphaEngine.Phases.proposal_record_leaves_regime
#print axioms AlphaEngine.Phases.unauthorized_apply_eq_none
#print axioms AlphaEngine.Phases.authorized_supply_still_noop
#print axioms AlphaEngine.Phases.granted_applyAuthorized_eq_step?
