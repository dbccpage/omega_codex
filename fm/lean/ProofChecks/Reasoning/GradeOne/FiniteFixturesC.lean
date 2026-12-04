import SignedCells
import SignedTotals
import SizeKeeping
import StableProfiles
import StepWeights
import TablePolynomial
import TableRoots
import UnitRows
import UseOnceTerms
import WeightedUpdate
import WitnessedTriples

namespace Reasoning.GradeOne.FiniteFixturesC

-- OWE-4535
theorem SignedCellsVerdicts :
    (type_of% @_root_.SignedCells.pos_boundary_closed) ∧
    (type_of% @_root_.SignedCells.mut_boundary_closed) :=
  ⟨@_root_.SignedCells.pos_boundary_closed,
   @_root_.SignedCells.mut_boundary_closed⟩

-- OWE-4536
theorem SignedTotalsVerdicts :
    (type_of% @_root_.SignedTotals.pos_partition) ∧
    (type_of% @_root_.SignedTotals.pos_opposite_pairs) ∧
    (type_of% @_root_.SignedTotals.pos_rest_one_sign) ∧
    (type_of% @_root_.SignedTotals.pos_total_exact) ∧
    (type_of% @_root_.SignedTotals.own_neg_partition) ∧
    (type_of% @_root_.SignedTotals.own_neg_opposite_pairs) ∧
    (type_of% @_root_.SignedTotals.own_neg_rest_one_sign) ∧
    (type_of% @_root_.SignedTotals.own_neg_total_exact) ∧
    (type_of% @_root_.SignedTotals.near_partition_partition) ∧
    (type_of% @_root_.SignedTotals.near_partition_opposite_pairs) ∧
    (type_of% @_root_.SignedTotals.near_partition_rest_one_sign) ∧
    (type_of% @_root_.SignedTotals.near_partition_total_exact) ∧
    (type_of% @_root_.SignedTotals.near_opposite_partition) ∧
    (type_of% @_root_.SignedTotals.near_opposite_opposite_pairs) ∧
    (type_of% @_root_.SignedTotals.near_opposite_rest_one_sign) ∧
    (type_of% @_root_.SignedTotals.near_opposite_total_exact) ∧
    (type_of% @_root_.SignedTotals.near_mixed_partition) ∧
    (type_of% @_root_.SignedTotals.near_mixed_opposite_pairs) ∧
    (type_of% @_root_.SignedTotals.near_mixed_rest_one_sign) ∧
    (type_of% @_root_.SignedTotals.near_mixed_total_exact) ∧
    (type_of% @_root_.SignedTotals.mut_partition) ∧
    (type_of% @_root_.SignedTotals.mut_opposite_pairs) ∧
    (type_of% @_root_.SignedTotals.mut_rest_one_sign) ∧
    (type_of% @_root_.SignedTotals.mut_total_exact) :=
  ⟨@_root_.SignedTotals.pos_partition,
   @_root_.SignedTotals.pos_opposite_pairs,
   @_root_.SignedTotals.pos_rest_one_sign,
   @_root_.SignedTotals.pos_total_exact,
   @_root_.SignedTotals.own_neg_partition,
   @_root_.SignedTotals.own_neg_opposite_pairs,
   @_root_.SignedTotals.own_neg_rest_one_sign,
   @_root_.SignedTotals.own_neg_total_exact,
   @_root_.SignedTotals.near_partition_partition,
   @_root_.SignedTotals.near_partition_opposite_pairs,
   @_root_.SignedTotals.near_partition_rest_one_sign,
   @_root_.SignedTotals.near_partition_total_exact,
   @_root_.SignedTotals.near_opposite_partition,
   @_root_.SignedTotals.near_opposite_opposite_pairs,
   @_root_.SignedTotals.near_opposite_rest_one_sign,
   @_root_.SignedTotals.near_opposite_total_exact,
   @_root_.SignedTotals.near_mixed_partition,
   @_root_.SignedTotals.near_mixed_opposite_pairs,
   @_root_.SignedTotals.near_mixed_rest_one_sign,
   @_root_.SignedTotals.near_mixed_total_exact,
   @_root_.SignedTotals.mut_partition,
   @_root_.SignedTotals.mut_opposite_pairs,
   @_root_.SignedTotals.mut_rest_one_sign,
   @_root_.SignedTotals.mut_total_exact⟩

-- OWE-4537
theorem SizeKeepingVerdicts :
    (type_of% @_root_.SizeKeeping.pos_size_keeping) ∧
    (type_of% @_root_.SizeKeeping.pos_image_exact) ∧
    (type_of% @_root_.SizeKeeping.own_neg_size_keeping) ∧
    (type_of% @_root_.SizeKeeping.own_neg_image_exact) ∧
    (type_of% @_root_.SizeKeeping.near_image_size_keeping) ∧
    (type_of% @_root_.SizeKeeping.near_image_image_exact) ∧
    (type_of% @_root_.SizeKeeping.mut_size_keeping) ∧
    (type_of% @_root_.SizeKeeping.mut_image_exact) :=
  ⟨@_root_.SizeKeeping.pos_size_keeping,
   @_root_.SizeKeeping.pos_image_exact,
   @_root_.SizeKeeping.own_neg_size_keeping,
   @_root_.SizeKeeping.own_neg_image_exact,
   @_root_.SizeKeeping.near_image_size_keeping,
   @_root_.SizeKeeping.near_image_image_exact,
   @_root_.SizeKeeping.mut_size_keeping,
   @_root_.SizeKeeping.mut_image_exact⟩

-- OWE-4538
theorem StableProfilesVerdicts :
    (type_of% @_root_.StableProfiles.pos_no_gain) ∧
    (type_of% @_root_.StableProfiles.own_neg_no_gain) ∧
    (type_of% @_root_.StableProfiles.near_gain_no_gain) ∧
    (type_of% @_root_.StableProfiles.mut_no_gain) :=
  ⟨@_root_.StableProfiles.pos_no_gain,
   @_root_.StableProfiles.own_neg_no_gain,
   @_root_.StableProfiles.near_gain_no_gain,
   @_root_.StableProfiles.mut_no_gain⟩

-- OWE-4539
theorem StepWeightsVerdicts :
    (type_of% @_root_.StepWeights.pos_nonnegative) ∧
    (type_of% @_root_.StepWeights.pos_rows_sum_to_one) ∧
    (type_of% @_root_.StepWeights.own_neg_nonnegative) ∧
    (type_of% @_root_.StepWeights.own_neg_rows_sum_to_one) ∧
    (type_of% @_root_.StepWeights.near_negative_nonnegative) ∧
    (type_of% @_root_.StepWeights.near_negative_rows_sum_to_one) ∧
    (type_of% @_root_.StepWeights.mut_nonnegative) ∧
    (type_of% @_root_.StepWeights.mut_rows_sum_to_one) :=
  ⟨@_root_.StepWeights.pos_nonnegative,
   @_root_.StepWeights.pos_rows_sum_to_one,
   @_root_.StepWeights.own_neg_nonnegative,
   @_root_.StepWeights.own_neg_rows_sum_to_one,
   @_root_.StepWeights.near_negative_nonnegative,
   @_root_.StepWeights.near_negative_rows_sum_to_one,
   @_root_.StepWeights.mut_nonnegative,
   @_root_.StepWeights.mut_rows_sum_to_one⟩

-- OWE-4540
theorem TablePolynomialVerdicts :
    (type_of% @_root_.TablePolynomial.pos_polynomial) ∧
    (type_of% @_root_.TablePolynomial.pos_roots_vanish) ∧
    (type_of% @_root_.TablePolynomial.pos_fences_change_sign) ∧
    (type_of% @_root_.TablePolynomial.own_neg_polynomial) ∧
    (type_of% @_root_.TablePolynomial.own_neg_roots_vanish) ∧
    (type_of% @_root_.TablePolynomial.own_neg_fences_change_sign) ∧
    (type_of% @_root_.TablePolynomial.near_coef_polynomial) ∧
    (type_of% @_root_.TablePolynomial.near_coef_roots_vanish) ∧
    (type_of% @_root_.TablePolynomial.near_coef_fences_change_sign) ∧
    (type_of% @_root_.TablePolynomial.near_root_polynomial) ∧
    (type_of% @_root_.TablePolynomial.near_root_roots_vanish) ∧
    (type_of% @_root_.TablePolynomial.near_root_fences_change_sign) ∧
    (type_of% @_root_.TablePolynomial.near_fence_polynomial) ∧
    (type_of% @_root_.TablePolynomial.near_fence_roots_vanish) ∧
    (type_of% @_root_.TablePolynomial.near_fence_fences_change_sign) :=
  ⟨@_root_.TablePolynomial.pos_polynomial,
   @_root_.TablePolynomial.pos_roots_vanish,
   @_root_.TablePolynomial.pos_fences_change_sign,
   @_root_.TablePolynomial.own_neg_polynomial,
   @_root_.TablePolynomial.own_neg_roots_vanish,
   @_root_.TablePolynomial.own_neg_fences_change_sign,
   @_root_.TablePolynomial.near_coef_polynomial,
   @_root_.TablePolynomial.near_coef_roots_vanish,
   @_root_.TablePolynomial.near_coef_fences_change_sign,
   @_root_.TablePolynomial.near_root_polynomial,
   @_root_.TablePolynomial.near_root_roots_vanish,
   @_root_.TablePolynomial.near_root_fences_change_sign,
   @_root_.TablePolynomial.near_fence_polynomial,
   @_root_.TablePolynomial.near_fence_roots_vanish,
   @_root_.TablePolynomial.near_fence_fences_change_sign⟩

-- OWE-4541
theorem TableRootsVerdicts :
    (type_of% @_root_.TableRoots.pos_polynomial) ∧
    (type_of% @_root_.TableRoots.pos_roots_vanish) ∧
    (type_of% @_root_.TableRoots.near_coef_polynomial) ∧
    (type_of% @_root_.TableRoots.near_coef_roots_vanish) ∧
    (type_of% @_root_.TableRoots.mut_polynomial) ∧
    (type_of% @_root_.TableRoots.mut_roots_vanish) :=
  ⟨@_root_.TableRoots.pos_polynomial,
   @_root_.TableRoots.pos_roots_vanish,
   @_root_.TableRoots.near_coef_polynomial,
   @_root_.TableRoots.near_coef_roots_vanish,
   @_root_.TableRoots.mut_polynomial,
   @_root_.TableRoots.mut_roots_vanish⟩

-- OWE-4542
theorem UnitRowsVerdicts :
    (type_of% @_root_.UnitRows.pos_unit_size) ∧
    (type_of% @_root_.UnitRows.own_neg_unit_size) ∧
    (type_of% @_root_.UnitRows.mut_unit_size) :=
  ⟨@_root_.UnitRows.pos_unit_size,
   @_root_.UnitRows.own_neg_unit_size,
   @_root_.UnitRows.mut_unit_size⟩

-- OWE-4543
theorem UseOnceTermsVerdicts :
    (type_of% @_root_.UseOnceTerms.pos_in_scope) ∧
    (type_of% @_root_.UseOnceTerms.pos_at_most_once) ∧
    (type_of% @_root_.UseOnceTerms.pos_at_least_once) ∧
    (type_of% @_root_.UseOnceTerms.pos_copy_kinds) ∧
    (type_of% @_root_.UseOnceTerms.pos_type_exact) ∧
    (type_of% @_root_.UseOnceTerms.own_neg_in_scope) ∧
    (type_of% @_root_.UseOnceTerms.own_neg_at_most_once) ∧
    (type_of% @_root_.UseOnceTerms.own_neg_at_least_once) ∧
    (type_of% @_root_.UseOnceTerms.own_neg_copy_kinds) ∧
    (type_of% @_root_.UseOnceTerms.own_neg_type_exact) ∧
    (type_of% @_root_.UseOnceTerms.near_unused_in_scope) ∧
    (type_of% @_root_.UseOnceTerms.near_unused_at_most_once) ∧
    (type_of% @_root_.UseOnceTerms.near_unused_at_least_once) ∧
    (type_of% @_root_.UseOnceTerms.near_unused_copy_kinds) ∧
    (type_of% @_root_.UseOnceTerms.near_unused_type_exact) ∧
    (type_of% @_root_.UseOnceTerms.near_type_in_scope) ∧
    (type_of% @_root_.UseOnceTerms.near_type_at_most_once) ∧
    (type_of% @_root_.UseOnceTerms.near_type_at_least_once) ∧
    (type_of% @_root_.UseOnceTerms.near_type_copy_kinds) ∧
    (type_of% @_root_.UseOnceTerms.near_type_type_exact) ∧
    (type_of% @_root_.UseOnceTerms.near_twice_in_scope) ∧
    (type_of% @_root_.UseOnceTerms.near_twice_at_most_once) ∧
    (type_of% @_root_.UseOnceTerms.near_twice_at_least_once) ∧
    (type_of% @_root_.UseOnceTerms.near_twice_copy_kinds) ∧
    (type_of% @_root_.UseOnceTerms.near_twice_type_exact) ∧
    (type_of% @_root_.UseOnceTerms.near_unbound_in_scope) ∧
    (type_of% @_root_.UseOnceTerms.near_unbound_at_most_once) ∧
    (type_of% @_root_.UseOnceTerms.near_unbound_at_least_once) ∧
    (type_of% @_root_.UseOnceTerms.near_unbound_copy_kinds) ∧
    (type_of% @_root_.UseOnceTerms.near_unbound_type_exact) ∧
    (type_of% @_root_.UseOnceTerms.mut_in_scope) ∧
    (type_of% @_root_.UseOnceTerms.mut_at_most_once) ∧
    (type_of% @_root_.UseOnceTerms.mut_at_least_once) ∧
    (type_of% @_root_.UseOnceTerms.mut_copy_kinds) ∧
    (type_of% @_root_.UseOnceTerms.mut_type_exact) :=
  ⟨@_root_.UseOnceTerms.pos_in_scope,
   @_root_.UseOnceTerms.pos_at_most_once,
   @_root_.UseOnceTerms.pos_at_least_once,
   @_root_.UseOnceTerms.pos_copy_kinds,
   @_root_.UseOnceTerms.pos_type_exact,
   @_root_.UseOnceTerms.own_neg_in_scope,
   @_root_.UseOnceTerms.own_neg_at_most_once,
   @_root_.UseOnceTerms.own_neg_at_least_once,
   @_root_.UseOnceTerms.own_neg_copy_kinds,
   @_root_.UseOnceTerms.own_neg_type_exact,
   @_root_.UseOnceTerms.near_unused_in_scope,
   @_root_.UseOnceTerms.near_unused_at_most_once,
   @_root_.UseOnceTerms.near_unused_at_least_once,
   @_root_.UseOnceTerms.near_unused_copy_kinds,
   @_root_.UseOnceTerms.near_unused_type_exact,
   @_root_.UseOnceTerms.near_type_in_scope,
   @_root_.UseOnceTerms.near_type_at_most_once,
   @_root_.UseOnceTerms.near_type_at_least_once,
   @_root_.UseOnceTerms.near_type_copy_kinds,
   @_root_.UseOnceTerms.near_type_type_exact,
   @_root_.UseOnceTerms.near_twice_in_scope,
   @_root_.UseOnceTerms.near_twice_at_most_once,
   @_root_.UseOnceTerms.near_twice_at_least_once,
   @_root_.UseOnceTerms.near_twice_copy_kinds,
   @_root_.UseOnceTerms.near_twice_type_exact,
   @_root_.UseOnceTerms.near_unbound_in_scope,
   @_root_.UseOnceTerms.near_unbound_at_most_once,
   @_root_.UseOnceTerms.near_unbound_at_least_once,
   @_root_.UseOnceTerms.near_unbound_copy_kinds,
   @_root_.UseOnceTerms.near_unbound_type_exact,
   @_root_.UseOnceTerms.mut_in_scope,
   @_root_.UseOnceTerms.mut_at_most_once,
   @_root_.UseOnceTerms.mut_at_least_once,
   @_root_.UseOnceTerms.mut_copy_kinds,
   @_root_.UseOnceTerms.mut_type_exact⟩

-- OWE-4544
theorem WeightedUpdateVerdicts :
    (type_of% @_root_.WeightedUpdate.pos_prior_normal) ∧
    (type_of% @_root_.WeightedUpdate.pos_likely_in_range) ∧
    (type_of% @_root_.WeightedUpdate.pos_evidence_positive) ∧
    (type_of% @_root_.WeightedUpdate.pos_results_exact) ∧
    (type_of% @_root_.WeightedUpdate.own_neg_prior_normal) ∧
    (type_of% @_root_.WeightedUpdate.own_neg_likely_in_range) ∧
    (type_of% @_root_.WeightedUpdate.own_neg_evidence_positive) ∧
    (type_of% @_root_.WeightedUpdate.own_neg_results_exact) ∧
    (type_of% @_root_.WeightedUpdate.near_prior_prior_normal) ∧
    (type_of% @_root_.WeightedUpdate.near_prior_likely_in_range) ∧
    (type_of% @_root_.WeightedUpdate.near_prior_evidence_positive) ∧
    (type_of% @_root_.WeightedUpdate.near_prior_results_exact) ∧
    (type_of% @_root_.WeightedUpdate.near_range_prior_normal) ∧
    (type_of% @_root_.WeightedUpdate.near_range_likely_in_range) ∧
    (type_of% @_root_.WeightedUpdate.near_range_evidence_positive) ∧
    (type_of% @_root_.WeightedUpdate.near_range_results_exact) ∧
    (type_of% @_root_.WeightedUpdate.near_zero_later_prior_normal) ∧
    (type_of% @_root_.WeightedUpdate.near_zero_later_likely_in_range) ∧
    (type_of% @_root_.WeightedUpdate.near_zero_later_evidence_positive) ∧
    (type_of% @_root_.WeightedUpdate.near_zero_later_results_exact) ∧
    (type_of% @_root_.WeightedUpdate.mut_prior_normal) ∧
    (type_of% @_root_.WeightedUpdate.mut_likely_in_range) ∧
    (type_of% @_root_.WeightedUpdate.mut_evidence_positive) ∧
    (type_of% @_root_.WeightedUpdate.mut_results_exact) :=
  ⟨@_root_.WeightedUpdate.pos_prior_normal,
   @_root_.WeightedUpdate.pos_likely_in_range,
   @_root_.WeightedUpdate.pos_evidence_positive,
   @_root_.WeightedUpdate.pos_results_exact,
   @_root_.WeightedUpdate.own_neg_prior_normal,
   @_root_.WeightedUpdate.own_neg_likely_in_range,
   @_root_.WeightedUpdate.own_neg_evidence_positive,
   @_root_.WeightedUpdate.own_neg_results_exact,
   @_root_.WeightedUpdate.near_prior_prior_normal,
   @_root_.WeightedUpdate.near_prior_likely_in_range,
   @_root_.WeightedUpdate.near_prior_evidence_positive,
   @_root_.WeightedUpdate.near_prior_results_exact,
   @_root_.WeightedUpdate.near_range_prior_normal,
   @_root_.WeightedUpdate.near_range_likely_in_range,
   @_root_.WeightedUpdate.near_range_evidence_positive,
   @_root_.WeightedUpdate.near_range_results_exact,
   @_root_.WeightedUpdate.near_zero_later_prior_normal,
   @_root_.WeightedUpdate.near_zero_later_likely_in_range,
   @_root_.WeightedUpdate.near_zero_later_evidence_positive,
   @_root_.WeightedUpdate.near_zero_later_results_exact,
   @_root_.WeightedUpdate.mut_prior_normal,
   @_root_.WeightedUpdate.mut_likely_in_range,
   @_root_.WeightedUpdate.mut_evidence_positive,
   @_root_.WeightedUpdate.mut_results_exact⟩

-- OWE-4545
theorem WitnessedTriplesVerdicts :
    (type_of% @_root_.WitnessedTriples.pos_cases_complete) ∧
    (type_of% @_root_.WitnessedTriples.pos_cases_hold) ∧
    (type_of% @_root_.WitnessedTriples.pos_refutation_exact) ∧
    (type_of% @_root_.WitnessedTriples.near_incomplete_cases_complete) ∧
    (type_of% @_root_.WitnessedTriples.near_incomplete_cases_hold) ∧
    (type_of% @_root_.WitnessedTriples.near_incomplete_refutation_exact) ∧
    (type_of% @_root_.WitnessedTriples.near_fails_cases_complete) ∧
    (type_of% @_root_.WitnessedTriples.near_fails_cases_hold) ∧
    (type_of% @_root_.WitnessedTriples.near_fails_refutation_exact) ∧
    (type_of% @_root_.WitnessedTriples.near_bad_counter_cases_complete) ∧
    (type_of% @_root_.WitnessedTriples.near_bad_counter_cases_hold) ∧
    (type_of% @_root_.WitnessedTriples.near_bad_counter_refutation_exact) ∧
    (type_of% @_root_.WitnessedTriples.mut_cases_complete) ∧
    (type_of% @_root_.WitnessedTriples.mut_cases_hold) ∧
    (type_of% @_root_.WitnessedTriples.mut_refutation_exact) :=
  ⟨@_root_.WitnessedTriples.pos_cases_complete,
   @_root_.WitnessedTriples.pos_cases_hold,
   @_root_.WitnessedTriples.pos_refutation_exact,
   @_root_.WitnessedTriples.near_incomplete_cases_complete,
   @_root_.WitnessedTriples.near_incomplete_cases_hold,
   @_root_.WitnessedTriples.near_incomplete_refutation_exact,
   @_root_.WitnessedTriples.near_fails_cases_complete,
   @_root_.WitnessedTriples.near_fails_cases_hold,
   @_root_.WitnessedTriples.near_fails_refutation_exact,
   @_root_.WitnessedTriples.near_bad_counter_cases_complete,
   @_root_.WitnessedTriples.near_bad_counter_cases_hold,
   @_root_.WitnessedTriples.near_bad_counter_refutation_exact,
   @_root_.WitnessedTriples.mut_cases_complete,
   @_root_.WitnessedTriples.mut_cases_hold,
   @_root_.WitnessedTriples.mut_refutation_exact⟩

end Reasoning.GradeOne.FiniteFixturesC
