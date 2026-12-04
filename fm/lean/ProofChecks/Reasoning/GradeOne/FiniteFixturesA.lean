import AnswerKeeping
import BoundAxioms
import BudgetedReleases
import ConfirmedRuns
import CycleWords
import DualEndpoints
import FaceProducts
import HingeDeficits
import IsolatedRoots
import JointPayoffs
import LoopProducts

namespace Reasoning.GradeOne.FiniteFixturesA

-- OWE-4513
theorem AnswerKeepingVerdicts :
    (type_of% @_root_.AnswerKeeping.pos_moduli_declared) ∧
    (type_of% @_root_.AnswerKeeping.pos_instances_counted) ∧
    (type_of% @_root_.AnswerKeeping.pos_answers_kept) ∧
    (type_of% @_root_.AnswerKeeping.near_skip_moduli_declared) ∧
    (type_of% @_root_.AnswerKeeping.near_skip_instances_counted) ∧
    (type_of% @_root_.AnswerKeeping.near_skip_answers_kept) ∧
    (type_of% @_root_.AnswerKeeping.near_modulus_moduli_declared) ∧
    (type_of% @_root_.AnswerKeeping.near_modulus_instances_counted) ∧
    (type_of% @_root_.AnswerKeeping.near_modulus_answers_kept) ∧
    (type_of% @_root_.AnswerKeeping.mut_moduli_declared) ∧
    (type_of% @_root_.AnswerKeeping.mut_instances_counted) ∧
    (type_of% @_root_.AnswerKeeping.mut_answers_kept) :=
  ⟨@_root_.AnswerKeeping.pos_moduli_declared,
   @_root_.AnswerKeeping.pos_instances_counted,
   @_root_.AnswerKeeping.pos_answers_kept,
   @_root_.AnswerKeeping.near_skip_moduli_declared,
   @_root_.AnswerKeeping.near_skip_instances_counted,
   @_root_.AnswerKeeping.near_skip_answers_kept,
   @_root_.AnswerKeeping.near_modulus_moduli_declared,
   @_root_.AnswerKeeping.near_modulus_instances_counted,
   @_root_.AnswerKeeping.near_modulus_answers_kept,
   @_root_.AnswerKeeping.mut_moduli_declared,
   @_root_.AnswerKeeping.mut_instances_counted,
   @_root_.AnswerKeeping.mut_answers_kept⟩

-- OWE-4514
theorem BoundAxiomsVerdicts :
    (type_of% @_root_.BoundAxioms.pos_rules_only) ∧
    (type_of% @_root_.BoundAxioms.pos_earlier_only) ∧
    (type_of% @_root_.BoundAxioms.pos_steps_match) ∧
    (type_of% @_root_.BoundAxioms.pos_concludes_last) ∧
    (type_of% @_root_.BoundAxioms.own_neg_rules_only) ∧
    (type_of% @_root_.BoundAxioms.own_neg_earlier_only) ∧
    (type_of% @_root_.BoundAxioms.own_neg_steps_match) ∧
    (type_of% @_root_.BoundAxioms.own_neg_concludes_last) ∧
    (type_of% @_root_.BoundAxioms.near_digest_rules_only) ∧
    (type_of% @_root_.BoundAxioms.near_digest_earlier_only) ∧
    (type_of% @_root_.BoundAxioms.near_digest_steps_match) ∧
    (type_of% @_root_.BoundAxioms.near_digest_concludes_last) ∧
    (type_of% @_root_.BoundAxioms.near_report_rules_only) ∧
    (type_of% @_root_.BoundAxioms.near_report_earlier_only) ∧
    (type_of% @_root_.BoundAxioms.near_report_steps_match) ∧
    (type_of% @_root_.BoundAxioms.near_report_concludes_last) ∧
    (type_of% @_root_.BoundAxioms.near_forward_rules_only) ∧
    (type_of% @_root_.BoundAxioms.near_forward_earlier_only) ∧
    (type_of% @_root_.BoundAxioms.near_forward_steps_match) ∧
    (type_of% @_root_.BoundAxioms.near_forward_concludes_last) ∧
    (type_of% @_root_.BoundAxioms.near_conclusion_rules_only) ∧
    (type_of% @_root_.BoundAxioms.near_conclusion_earlier_only) ∧
    (type_of% @_root_.BoundAxioms.near_conclusion_steps_match) ∧
    (type_of% @_root_.BoundAxioms.near_conclusion_concludes_last) ∧
    (type_of% @_root_.BoundAxioms.mut_rules_only) ∧
    (type_of% @_root_.BoundAxioms.mut_earlier_only) ∧
    (type_of% @_root_.BoundAxioms.mut_steps_match) ∧
    (type_of% @_root_.BoundAxioms.mut_concludes_last) :=
  ⟨@_root_.BoundAxioms.pos_rules_only,
   @_root_.BoundAxioms.pos_earlier_only,
   @_root_.BoundAxioms.pos_steps_match,
   @_root_.BoundAxioms.pos_concludes_last,
   @_root_.BoundAxioms.own_neg_rules_only,
   @_root_.BoundAxioms.own_neg_earlier_only,
   @_root_.BoundAxioms.own_neg_steps_match,
   @_root_.BoundAxioms.own_neg_concludes_last,
   @_root_.BoundAxioms.near_digest_rules_only,
   @_root_.BoundAxioms.near_digest_earlier_only,
   @_root_.BoundAxioms.near_digest_steps_match,
   @_root_.BoundAxioms.near_digest_concludes_last,
   @_root_.BoundAxioms.near_report_rules_only,
   @_root_.BoundAxioms.near_report_earlier_only,
   @_root_.BoundAxioms.near_report_steps_match,
   @_root_.BoundAxioms.near_report_concludes_last,
   @_root_.BoundAxioms.near_forward_rules_only,
   @_root_.BoundAxioms.near_forward_earlier_only,
   @_root_.BoundAxioms.near_forward_steps_match,
   @_root_.BoundAxioms.near_forward_concludes_last,
   @_root_.BoundAxioms.near_conclusion_rules_only,
   @_root_.BoundAxioms.near_conclusion_earlier_only,
   @_root_.BoundAxioms.near_conclusion_steps_match,
   @_root_.BoundAxioms.near_conclusion_concludes_last,
   @_root_.BoundAxioms.mut_rules_only,
   @_root_.BoundAxioms.mut_earlier_only,
   @_root_.BoundAxioms.mut_steps_match,
   @_root_.BoundAxioms.mut_concludes_last⟩

-- OWE-4515
theorem BudgetedReleasesVerdicts :
    (type_of% @_root_.BudgetedReleases.pos_within_budget) ∧
    (type_of% @_root_.BudgetedReleases.pos_ledger_exact) ∧
    (type_of% @_root_.BudgetedReleases.pos_joint_classes) ∧
    (type_of% @_root_.BudgetedReleases.own_neg_within_budget) ∧
    (type_of% @_root_.BudgetedReleases.own_neg_ledger_exact) ∧
    (type_of% @_root_.BudgetedReleases.own_neg_joint_classes) ∧
    (type_of% @_root_.BudgetedReleases.near_ledger_within_budget) ∧
    (type_of% @_root_.BudgetedReleases.near_ledger_ledger_exact) ∧
    (type_of% @_root_.BudgetedReleases.near_ledger_joint_classes) ∧
    (type_of% @_root_.BudgetedReleases.near_class_within_budget) ∧
    (type_of% @_root_.BudgetedReleases.near_class_ledger_exact) ∧
    (type_of% @_root_.BudgetedReleases.near_class_joint_classes) ∧
    (type_of% @_root_.BudgetedReleases.near_over_within_budget) ∧
    (type_of% @_root_.BudgetedReleases.near_over_ledger_exact) ∧
    (type_of% @_root_.BudgetedReleases.near_over_joint_classes) ∧
    (type_of% @_root_.BudgetedReleases.mut_within_budget) ∧
    (type_of% @_root_.BudgetedReleases.mut_ledger_exact) ∧
    (type_of% @_root_.BudgetedReleases.mut_joint_classes) :=
  ⟨@_root_.BudgetedReleases.pos_within_budget,
   @_root_.BudgetedReleases.pos_ledger_exact,
   @_root_.BudgetedReleases.pos_joint_classes,
   @_root_.BudgetedReleases.own_neg_within_budget,
   @_root_.BudgetedReleases.own_neg_ledger_exact,
   @_root_.BudgetedReleases.own_neg_joint_classes,
   @_root_.BudgetedReleases.near_ledger_within_budget,
   @_root_.BudgetedReleases.near_ledger_ledger_exact,
   @_root_.BudgetedReleases.near_ledger_joint_classes,
   @_root_.BudgetedReleases.near_class_within_budget,
   @_root_.BudgetedReleases.near_class_ledger_exact,
   @_root_.BudgetedReleases.near_class_joint_classes,
   @_root_.BudgetedReleases.near_over_within_budget,
   @_root_.BudgetedReleases.near_over_ledger_exact,
   @_root_.BudgetedReleases.near_over_joint_classes,
   @_root_.BudgetedReleases.mut_within_budget,
   @_root_.BudgetedReleases.mut_ledger_exact,
   @_root_.BudgetedReleases.mut_joint_classes⟩

-- OWE-4516
theorem ConfirmedRunsVerdicts :
    (type_of% @_root_.ConfirmedRuns.pos_decreasing) ∧
    (type_of% @_root_.ConfirmedRuns.pos_external) ∧
    (type_of% @_root_.ConfirmedRuns.pos_output_recomputed) ∧
    (type_of% @_root_.ConfirmedRuns.own_neg_decreasing) ∧
    (type_of% @_root_.ConfirmedRuns.own_neg_external) ∧
    (type_of% @_root_.ConfirmedRuns.own_neg_output_recomputed) ∧
    (type_of% @_root_.ConfirmedRuns.near_self_decreasing) ∧
    (type_of% @_root_.ConfirmedRuns.near_self_external) ∧
    (type_of% @_root_.ConfirmedRuns.near_self_output_recomputed) ∧
    (type_of% @_root_.ConfirmedRuns.near_still_decreasing) ∧
    (type_of% @_root_.ConfirmedRuns.near_still_external) ∧
    (type_of% @_root_.ConfirmedRuns.near_still_output_recomputed) ∧
    (type_of% @_root_.ConfirmedRuns.mut_decreasing) ∧
    (type_of% @_root_.ConfirmedRuns.mut_external) ∧
    (type_of% @_root_.ConfirmedRuns.mut_output_recomputed) :=
  ⟨@_root_.ConfirmedRuns.pos_decreasing,
   @_root_.ConfirmedRuns.pos_external,
   @_root_.ConfirmedRuns.pos_output_recomputed,
   @_root_.ConfirmedRuns.own_neg_decreasing,
   @_root_.ConfirmedRuns.own_neg_external,
   @_root_.ConfirmedRuns.own_neg_output_recomputed,
   @_root_.ConfirmedRuns.near_self_decreasing,
   @_root_.ConfirmedRuns.near_self_external,
   @_root_.ConfirmedRuns.near_self_output_recomputed,
   @_root_.ConfirmedRuns.near_still_decreasing,
   @_root_.ConfirmedRuns.near_still_external,
   @_root_.ConfirmedRuns.near_still_output_recomputed,
   @_root_.ConfirmedRuns.mut_decreasing,
   @_root_.ConfirmedRuns.mut_external,
   @_root_.ConfirmedRuns.mut_output_recomputed⟩

-- OWE-4517
theorem CycleWordsVerdicts :
    (type_of% @_root_.CycleWords.pos_one_class) ∧
    (type_of% @_root_.CycleWords.pos_span_least) ∧
    (type_of% @_root_.CycleWords.pos_lead_least) ∧
    (type_of% @_root_.CycleWords.own_neg_one_class) ∧
    (type_of% @_root_.CycleWords.own_neg_span_least) ∧
    (type_of% @_root_.CycleWords.own_neg_lead_least) ∧
    (type_of% @_root_.CycleWords.near_span_one_class) ∧
    (type_of% @_root_.CycleWords.near_span_span_least) ∧
    (type_of% @_root_.CycleWords.near_span_lead_least) ∧
    (type_of% @_root_.CycleWords.near_lead_one_class) ∧
    (type_of% @_root_.CycleWords.near_lead_span_least) ∧
    (type_of% @_root_.CycleWords.near_lead_lead_least) ∧
    (type_of% @_root_.CycleWords.near_stray_one_class) ∧
    (type_of% @_root_.CycleWords.near_stray_span_least) ∧
    (type_of% @_root_.CycleWords.near_stray_lead_least) :=
  ⟨@_root_.CycleWords.pos_one_class,
   @_root_.CycleWords.pos_span_least,
   @_root_.CycleWords.pos_lead_least,
   @_root_.CycleWords.own_neg_one_class,
   @_root_.CycleWords.own_neg_span_least,
   @_root_.CycleWords.own_neg_lead_least,
   @_root_.CycleWords.near_span_one_class,
   @_root_.CycleWords.near_span_span_least,
   @_root_.CycleWords.near_span_lead_least,
   @_root_.CycleWords.near_lead_one_class,
   @_root_.CycleWords.near_lead_span_least,
   @_root_.CycleWords.near_lead_lead_least,
   @_root_.CycleWords.near_stray_one_class,
   @_root_.CycleWords.near_stray_span_least,
   @_root_.CycleWords.near_stray_lead_least⟩

-- OWE-4518
theorem DualEndpointsVerdicts :
    (type_of% @_root_.DualEndpoints.pos_no_mutual_wait) ∧
    (type_of% @_root_.DualEndpoints.pos_sends_matched) ∧
    (type_of% @_root_.DualEndpoints.pos_never_stuck) ∧
    (type_of% @_root_.DualEndpoints.pos_end_reached) ∧
    (type_of% @_root_.DualEndpoints.own_neg_no_mutual_wait) ∧
    (type_of% @_root_.DualEndpoints.own_neg_sends_matched) ∧
    (type_of% @_root_.DualEndpoints.own_neg_never_stuck) ∧
    (type_of% @_root_.DualEndpoints.own_neg_end_reached) ∧
    (type_of% @_root_.DualEndpoints.near_unmatched_no_mutual_wait) ∧
    (type_of% @_root_.DualEndpoints.near_unmatched_sends_matched) ∧
    (type_of% @_root_.DualEndpoints.near_unmatched_never_stuck) ∧
    (type_of% @_root_.DualEndpoints.near_unmatched_end_reached) ∧
    (type_of% @_root_.DualEndpoints.near_stuck_no_mutual_wait) ∧
    (type_of% @_root_.DualEndpoints.near_stuck_sends_matched) ∧
    (type_of% @_root_.DualEndpoints.near_stuck_never_stuck) ∧
    (type_of% @_root_.DualEndpoints.near_stuck_end_reached) ∧
    (type_of% @_root_.DualEndpoints.near_no_end_no_mutual_wait) ∧
    (type_of% @_root_.DualEndpoints.near_no_end_sends_matched) ∧
    (type_of% @_root_.DualEndpoints.near_no_end_never_stuck) ∧
    (type_of% @_root_.DualEndpoints.near_no_end_end_reached) ∧
    (type_of% @_root_.DualEndpoints.mut_no_mutual_wait) ∧
    (type_of% @_root_.DualEndpoints.mut_sends_matched) ∧
    (type_of% @_root_.DualEndpoints.mut_never_stuck) ∧
    (type_of% @_root_.DualEndpoints.mut_end_reached) :=
  ⟨@_root_.DualEndpoints.pos_no_mutual_wait,
   @_root_.DualEndpoints.pos_sends_matched,
   @_root_.DualEndpoints.pos_never_stuck,
   @_root_.DualEndpoints.pos_end_reached,
   @_root_.DualEndpoints.own_neg_no_mutual_wait,
   @_root_.DualEndpoints.own_neg_sends_matched,
   @_root_.DualEndpoints.own_neg_never_stuck,
   @_root_.DualEndpoints.own_neg_end_reached,
   @_root_.DualEndpoints.near_unmatched_no_mutual_wait,
   @_root_.DualEndpoints.near_unmatched_sends_matched,
   @_root_.DualEndpoints.near_unmatched_never_stuck,
   @_root_.DualEndpoints.near_unmatched_end_reached,
   @_root_.DualEndpoints.near_stuck_no_mutual_wait,
   @_root_.DualEndpoints.near_stuck_sends_matched,
   @_root_.DualEndpoints.near_stuck_never_stuck,
   @_root_.DualEndpoints.near_stuck_end_reached,
   @_root_.DualEndpoints.near_no_end_no_mutual_wait,
   @_root_.DualEndpoints.near_no_end_sends_matched,
   @_root_.DualEndpoints.near_no_end_never_stuck,
   @_root_.DualEndpoints.near_no_end_end_reached,
   @_root_.DualEndpoints.mut_no_mutual_wait,
   @_root_.DualEndpoints.mut_sends_matched,
   @_root_.DualEndpoints.mut_never_stuck,
   @_root_.DualEndpoints.mut_end_reached⟩

-- OWE-4519
theorem FaceProductsVerdicts :
    (type_of% @_root_.FaceProducts.pos_links_permute) ∧
    (type_of% @_root_.FaceProducts.pos_walk_closed) ∧
    (type_of% @_root_.FaceProducts.pos_ordered_product) ∧
    (type_of% @_root_.FaceProducts.own_neg_links_permute) ∧
    (type_of% @_root_.FaceProducts.own_neg_walk_closed) ∧
    (type_of% @_root_.FaceProducts.own_neg_ordered_product) ∧
    (type_of% @_root_.FaceProducts.near_open_links_permute) ∧
    (type_of% @_root_.FaceProducts.near_open_walk_closed) ∧
    (type_of% @_root_.FaceProducts.near_open_ordered_product) ∧
    (type_of% @_root_.FaceProducts.near_order_links_permute) ∧
    (type_of% @_root_.FaceProducts.near_order_walk_closed) ∧
    (type_of% @_root_.FaceProducts.near_order_ordered_product) ∧
    (type_of% @_root_.FaceProducts.near_perm_links_permute) ∧
    (type_of% @_root_.FaceProducts.near_perm_walk_closed) ∧
    (type_of% @_root_.FaceProducts.near_perm_ordered_product) ∧
    (type_of% @_root_.FaceProducts.mut_links_permute) ∧
    (type_of% @_root_.FaceProducts.mut_walk_closed) ∧
    (type_of% @_root_.FaceProducts.mut_ordered_product) :=
  ⟨@_root_.FaceProducts.pos_links_permute,
   @_root_.FaceProducts.pos_walk_closed,
   @_root_.FaceProducts.pos_ordered_product,
   @_root_.FaceProducts.own_neg_links_permute,
   @_root_.FaceProducts.own_neg_walk_closed,
   @_root_.FaceProducts.own_neg_ordered_product,
   @_root_.FaceProducts.near_open_links_permute,
   @_root_.FaceProducts.near_open_walk_closed,
   @_root_.FaceProducts.near_open_ordered_product,
   @_root_.FaceProducts.near_order_links_permute,
   @_root_.FaceProducts.near_order_walk_closed,
   @_root_.FaceProducts.near_order_ordered_product,
   @_root_.FaceProducts.near_perm_links_permute,
   @_root_.FaceProducts.near_perm_walk_closed,
   @_root_.FaceProducts.near_perm_ordered_product,
   @_root_.FaceProducts.mut_links_permute,
   @_root_.FaceProducts.mut_walk_closed,
   @_root_.FaceProducts.mut_ordered_product⟩

-- OWE-4520
theorem HingeDeficitsVerdicts :
    (type_of% @_root_.HingeDeficits.pos_nondegenerate) ∧
    (type_of% @_root_.HingeDeficits.pos_angles_exact) ∧
    (type_of% @_root_.HingeDeficits.pos_incidence) ∧
    (type_of% @_root_.HingeDeficits.pos_deficits) ∧
    (type_of% @_root_.HingeDeficits.pos_total) ∧
    (type_of% @_root_.HingeDeficits.own_neg_nondegenerate) ∧
    (type_of% @_root_.HingeDeficits.own_neg_angles_exact) ∧
    (type_of% @_root_.HingeDeficits.own_neg_incidence) ∧
    (type_of% @_root_.HingeDeficits.own_neg_deficits) ∧
    (type_of% @_root_.HingeDeficits.own_neg_total) ∧
    (type_of% @_root_.HingeDeficits.near_deficit_nondegenerate) ∧
    (type_of% @_root_.HingeDeficits.near_deficit_angles_exact) ∧
    (type_of% @_root_.HingeDeficits.near_deficit_incidence) ∧
    (type_of% @_root_.HingeDeficits.near_deficit_deficits) ∧
    (type_of% @_root_.HingeDeficits.near_deficit_total) ∧
    (type_of% @_root_.HingeDeficits.near_total_nondegenerate) ∧
    (type_of% @_root_.HingeDeficits.near_total_angles_exact) ∧
    (type_of% @_root_.HingeDeficits.near_total_incidence) ∧
    (type_of% @_root_.HingeDeficits.near_total_deficits) ∧
    (type_of% @_root_.HingeDeficits.near_total_total) ∧
    (type_of% @_root_.HingeDeficits.near_flat_nondegenerate) ∧
    (type_of% @_root_.HingeDeficits.near_flat_angles_exact) ∧
    (type_of% @_root_.HingeDeficits.near_flat_incidence) ∧
    (type_of% @_root_.HingeDeficits.near_flat_deficits) ∧
    (type_of% @_root_.HingeDeficits.near_flat_total) ∧
    (type_of% @_root_.HingeDeficits.near_skew_nondegenerate) ∧
    (type_of% @_root_.HingeDeficits.near_skew_angles_exact) ∧
    (type_of% @_root_.HingeDeficits.near_skew_incidence) ∧
    (type_of% @_root_.HingeDeficits.near_skew_deficits) ∧
    (type_of% @_root_.HingeDeficits.near_skew_total) ∧
    (type_of% @_root_.HingeDeficits.mut_nondegenerate) ∧
    (type_of% @_root_.HingeDeficits.mut_angles_exact) ∧
    (type_of% @_root_.HingeDeficits.mut_incidence) ∧
    (type_of% @_root_.HingeDeficits.mut_deficits) ∧
    (type_of% @_root_.HingeDeficits.mut_total) :=
  ⟨@_root_.HingeDeficits.pos_nondegenerate,
   @_root_.HingeDeficits.pos_angles_exact,
   @_root_.HingeDeficits.pos_incidence,
   @_root_.HingeDeficits.pos_deficits,
   @_root_.HingeDeficits.pos_total,
   @_root_.HingeDeficits.own_neg_nondegenerate,
   @_root_.HingeDeficits.own_neg_angles_exact,
   @_root_.HingeDeficits.own_neg_incidence,
   @_root_.HingeDeficits.own_neg_deficits,
   @_root_.HingeDeficits.own_neg_total,
   @_root_.HingeDeficits.near_deficit_nondegenerate,
   @_root_.HingeDeficits.near_deficit_angles_exact,
   @_root_.HingeDeficits.near_deficit_incidence,
   @_root_.HingeDeficits.near_deficit_deficits,
   @_root_.HingeDeficits.near_deficit_total,
   @_root_.HingeDeficits.near_total_nondegenerate,
   @_root_.HingeDeficits.near_total_angles_exact,
   @_root_.HingeDeficits.near_total_incidence,
   @_root_.HingeDeficits.near_total_deficits,
   @_root_.HingeDeficits.near_total_total,
   @_root_.HingeDeficits.near_flat_nondegenerate,
   @_root_.HingeDeficits.near_flat_angles_exact,
   @_root_.HingeDeficits.near_flat_incidence,
   @_root_.HingeDeficits.near_flat_deficits,
   @_root_.HingeDeficits.near_flat_total,
   @_root_.HingeDeficits.near_skew_nondegenerate,
   @_root_.HingeDeficits.near_skew_angles_exact,
   @_root_.HingeDeficits.near_skew_incidence,
   @_root_.HingeDeficits.near_skew_deficits,
   @_root_.HingeDeficits.near_skew_total,
   @_root_.HingeDeficits.mut_nondegenerate,
   @_root_.HingeDeficits.mut_angles_exact,
   @_root_.HingeDeficits.mut_incidence,
   @_root_.HingeDeficits.mut_deficits,
   @_root_.HingeDeficits.mut_total⟩

-- OWE-4521
theorem IsolatedRootsVerdicts :
    (type_of% @_root_.IsolatedRoots.pos_squarefree) ∧
    (type_of% @_root_.IsolatedRoots.pos_ends_not_roots) ∧
    (type_of% @_root_.IsolatedRoots.pos_isolating) ∧
    (type_of% @_root_.IsolatedRoots.pos_values_exact) ∧
    (type_of% @_root_.IsolatedRoots.own_neg_squarefree) ∧
    (type_of% @_root_.IsolatedRoots.own_neg_ends_not_roots) ∧
    (type_of% @_root_.IsolatedRoots.own_neg_isolating) ∧
    (type_of% @_root_.IsolatedRoots.own_neg_values_exact) ∧
    (type_of% @_root_.IsolatedRoots.near_value_squarefree) ∧
    (type_of% @_root_.IsolatedRoots.near_value_ends_not_roots) ∧
    (type_of% @_root_.IsolatedRoots.near_value_isolating) ∧
    (type_of% @_root_.IsolatedRoots.near_value_values_exact) ∧
    (type_of% @_root_.IsolatedRoots.near_repeated_squarefree) ∧
    (type_of% @_root_.IsolatedRoots.near_repeated_ends_not_roots) ∧
    (type_of% @_root_.IsolatedRoots.near_repeated_isolating) ∧
    (type_of% @_root_.IsolatedRoots.near_repeated_values_exact) ∧
    (type_of% @_root_.IsolatedRoots.near_end_root_squarefree) ∧
    (type_of% @_root_.IsolatedRoots.near_end_root_ends_not_roots) ∧
    (type_of% @_root_.IsolatedRoots.near_end_root_isolating) ∧
    (type_of% @_root_.IsolatedRoots.near_end_root_values_exact) ∧
    (type_of% @_root_.IsolatedRoots.near_wide_squarefree) ∧
    (type_of% @_root_.IsolatedRoots.near_wide_ends_not_roots) ∧
    (type_of% @_root_.IsolatedRoots.near_wide_isolating) ∧
    (type_of% @_root_.IsolatedRoots.near_wide_values_exact) ∧
    (type_of% @_root_.IsolatedRoots.mut_squarefree) ∧
    (type_of% @_root_.IsolatedRoots.mut_ends_not_roots) ∧
    (type_of% @_root_.IsolatedRoots.mut_isolating) ∧
    (type_of% @_root_.IsolatedRoots.mut_values_exact) :=
  ⟨@_root_.IsolatedRoots.pos_squarefree,
   @_root_.IsolatedRoots.pos_ends_not_roots,
   @_root_.IsolatedRoots.pos_isolating,
   @_root_.IsolatedRoots.pos_values_exact,
   @_root_.IsolatedRoots.own_neg_squarefree,
   @_root_.IsolatedRoots.own_neg_ends_not_roots,
   @_root_.IsolatedRoots.own_neg_isolating,
   @_root_.IsolatedRoots.own_neg_values_exact,
   @_root_.IsolatedRoots.near_value_squarefree,
   @_root_.IsolatedRoots.near_value_ends_not_roots,
   @_root_.IsolatedRoots.near_value_isolating,
   @_root_.IsolatedRoots.near_value_values_exact,
   @_root_.IsolatedRoots.near_repeated_squarefree,
   @_root_.IsolatedRoots.near_repeated_ends_not_roots,
   @_root_.IsolatedRoots.near_repeated_isolating,
   @_root_.IsolatedRoots.near_repeated_values_exact,
   @_root_.IsolatedRoots.near_end_root_squarefree,
   @_root_.IsolatedRoots.near_end_root_ends_not_roots,
   @_root_.IsolatedRoots.near_end_root_isolating,
   @_root_.IsolatedRoots.near_end_root_values_exact,
   @_root_.IsolatedRoots.near_wide_squarefree,
   @_root_.IsolatedRoots.near_wide_ends_not_roots,
   @_root_.IsolatedRoots.near_wide_isolating,
   @_root_.IsolatedRoots.near_wide_values_exact,
   @_root_.IsolatedRoots.mut_squarefree,
   @_root_.IsolatedRoots.mut_ends_not_roots,
   @_root_.IsolatedRoots.mut_isolating,
   @_root_.IsolatedRoots.mut_values_exact⟩

-- OWE-4522
theorem JointPayoffsVerdicts :
    (type_of% @_root_.JointPayoffs.pos_claims_match) ∧
    (type_of% @_root_.JointPayoffs.mut_claims_match) :=
  ⟨@_root_.JointPayoffs.pos_claims_match,
   @_root_.JointPayoffs.mut_claims_match⟩

-- OWE-4523
theorem LoopProductsVerdicts :
    (type_of% @_root_.LoopProducts.pos_gram_positive) ∧
    (type_of% @_root_.LoopProducts.pos_turns_rotate) ∧
    (type_of% @_root_.LoopProducts.pos_ordered_closure) ∧
    (type_of% @_root_.LoopProducts.pos_open_stays_open) ∧
    (type_of% @_root_.LoopProducts.own_neg_gram_positive) ∧
    (type_of% @_root_.LoopProducts.own_neg_turns_rotate) ∧
    (type_of% @_root_.LoopProducts.own_neg_ordered_closure) ∧
    (type_of% @_root_.LoopProducts.own_neg_open_stays_open) ∧
    (type_of% @_root_.LoopProducts.near_gram_gram_positive) ∧
    (type_of% @_root_.LoopProducts.near_gram_turns_rotate) ∧
    (type_of% @_root_.LoopProducts.near_gram_ordered_closure) ∧
    (type_of% @_root_.LoopProducts.near_gram_open_stays_open) ∧
    (type_of% @_root_.LoopProducts.near_reflect_gram_positive) ∧
    (type_of% @_root_.LoopProducts.near_reflect_turns_rotate) ∧
    (type_of% @_root_.LoopProducts.near_reflect_ordered_closure) ∧
    (type_of% @_root_.LoopProducts.near_reflect_open_stays_open) ∧
    (type_of% @_root_.LoopProducts.near_open_identity_gram_positive) ∧
    (type_of% @_root_.LoopProducts.near_open_identity_turns_rotate) ∧
    (type_of% @_root_.LoopProducts.near_open_identity_ordered_closure) ∧
    (type_of% @_root_.LoopProducts.near_open_identity_open_stays_open) ∧
    (type_of% @_root_.LoopProducts.mut_gram_positive) ∧
    (type_of% @_root_.LoopProducts.mut_turns_rotate) ∧
    (type_of% @_root_.LoopProducts.mut_ordered_closure) ∧
    (type_of% @_root_.LoopProducts.mut_open_stays_open) :=
  ⟨@_root_.LoopProducts.pos_gram_positive,
   @_root_.LoopProducts.pos_turns_rotate,
   @_root_.LoopProducts.pos_ordered_closure,
   @_root_.LoopProducts.pos_open_stays_open,
   @_root_.LoopProducts.own_neg_gram_positive,
   @_root_.LoopProducts.own_neg_turns_rotate,
   @_root_.LoopProducts.own_neg_ordered_closure,
   @_root_.LoopProducts.own_neg_open_stays_open,
   @_root_.LoopProducts.near_gram_gram_positive,
   @_root_.LoopProducts.near_gram_turns_rotate,
   @_root_.LoopProducts.near_gram_ordered_closure,
   @_root_.LoopProducts.near_gram_open_stays_open,
   @_root_.LoopProducts.near_reflect_gram_positive,
   @_root_.LoopProducts.near_reflect_turns_rotate,
   @_root_.LoopProducts.near_reflect_ordered_closure,
   @_root_.LoopProducts.near_reflect_open_stays_open,
   @_root_.LoopProducts.near_open_identity_gram_positive,
   @_root_.LoopProducts.near_open_identity_turns_rotate,
   @_root_.LoopProducts.near_open_identity_ordered_closure,
   @_root_.LoopProducts.near_open_identity_open_stays_open,
   @_root_.LoopProducts.mut_gram_positive,
   @_root_.LoopProducts.mut_turns_rotate,
   @_root_.LoopProducts.mut_ordered_closure,
   @_root_.LoopProducts.mut_open_stays_open⟩

end Reasoning.GradeOne.FiniteFixturesA
