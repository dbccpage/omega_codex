import ClassOperations
import ClosedFaces
import CommutingChecks
import DistanceForm
import FarBlind
import FilteredPages
import ForcedDifferences
import JointRank
import OrderedSplits
import SideReduction
import SplitWeights
import SquareOne

namespace Reasoning.ExactMeasurementTables

-- OWE-3373

theorem class_operations_pos_natural : type_of% @ClassOperations.pos_natural :=
  @ClassOperations.pos_natural

theorem class_operations_near_natural_natural : type_of% @ClassOperations.near_natural_natural :=
  @ClassOperations.near_natural_natural

-- OWE-3374

theorem class_operations_pos_test_cocycles : type_of% @ClassOperations.pos_test_cocycles :=
  @ClassOperations.pos_test_cocycles

theorem class_operations_pos_class_kept : type_of% @ClassOperations.pos_class_kept :=
  @ClassOperations.pos_class_kept

-- OWE-3375

theorem closed_faces_pos_walks_ok : type_of% @ClosedFaces.pos_walks_ok :=
  @ClosedFaces.pos_walks_ok

theorem closed_faces_pos_faces_match : type_of% @ClosedFaces.pos_faces_match :=
  @ClosedFaces.pos_faces_match

theorem closed_faces_pos_closed : type_of% @ClosedFaces.pos_closed :=
  @ClosedFaces.pos_closed

theorem closed_faces_own_neg_closed : type_of% @ClosedFaces.own_neg_closed :=
  @ClosedFaces.own_neg_closed

-- OWE-3376

theorem commuting_checks_pos_checks_commute : type_of% @CommutingChecks.pos_checks_commute :=
  @CommutingChecks.pos_checks_commute

theorem commuting_checks_pos_readings_exact : type_of% @CommutingChecks.pos_readings_exact :=
  @CommutingChecks.pos_readings_exact

theorem commuting_checks_pos_readings_distinct : type_of% @CommutingChecks.pos_readings_distinct :=
  @CommutingChecks.pos_readings_distinct

theorem commuting_checks_near_anti_checks_commute : type_of% @CommutingChecks.near_anti_checks_commute :=
  @CommutingChecks.near_anti_checks_commute

-- OWE-3377

theorem distance_form_pos_form_positive : type_of% @DistanceForm.pos_form_positive :=
  @DistanceForm.pos_form_positive

theorem distance_form_pos_first_nonpositive : type_of% @DistanceForm.pos_first_nonpositive :=
  @DistanceForm.pos_first_nonpositive

theorem distance_form_own_neg_first_nonpositive : type_of% @DistanceForm.own_neg_first_nonpositive :=
  @DistanceForm.own_neg_first_nonpositive

theorem distance_form_near_degenerate_first_nonpositive : type_of% @DistanceForm.near_degenerate_first_nonpositive :=
  @DistanceForm.near_degenerate_first_nonpositive

theorem distance_form_mut_first_nonpositive : type_of% @DistanceForm.mut_first_nonpositive :=
  @DistanceForm.mut_first_nonpositive

-- OWE-3378

theorem far_blind_pos_splits_valid : type_of% @FarBlind.pos_splits_valid :=
  @FarBlind.pos_splits_valid

theorem far_blind_pos_table_exact : type_of% @FarBlind.pos_table_exact :=
  @FarBlind.pos_table_exact

theorem far_blind_pos_far_choice_blind : type_of% @FarBlind.pos_far_choice_blind :=
  @FarBlind.pos_far_choice_blind

-- OWE-3379

theorem filtered_pages_pos_steps_recomputed : type_of% @FilteredPages.pos_steps_recomputed :=
  @FilteredPages.pos_steps_recomputed

theorem filtered_pages_pos_pages_recomputed : type_of% @FilteredPages.pos_pages_recomputed :=
  @FilteredPages.pos_pages_recomputed

theorem filtered_pages_pos_square_zero : type_of% @FilteredPages.pos_square_zero :=
  @FilteredPages.pos_square_zero

-- OWE-3380

theorem forced_differences_pos_acyclic : type_of% @ForcedDifferences.pos_acyclic :=
  @ForcedDifferences.pos_acyclic

theorem forced_differences_pos_observed_exact : type_of% @ForcedDifferences.pos_observed_exact :=
  @ForcedDifferences.pos_observed_exact

theorem forced_differences_pos_forced_exact : type_of% @ForcedDifferences.pos_forced_exact :=
  @ForcedDifferences.pos_forced_exact

theorem forced_differences_near_cycle_acyclic : type_of% @ForcedDifferences.near_cycle_acyclic :=
  @ForcedDifferences.near_cycle_acyclic

-- OWE-3381

theorem joint_rank_pos_unit_size : type_of% @JointRank.pos_unit_size :=
  @JointRank.pos_unit_size

theorem joint_rank_pos_rank_exact : type_of% @JointRank.pos_rank_exact :=
  @JointRank.pos_rank_exact

theorem joint_rank_own_neg_unit_size : type_of% @JointRank.own_neg_unit_size :=
  @JointRank.own_neg_unit_size

theorem joint_rank_own_neg_rank_exact : type_of% @JointRank.own_neg_rank_exact :=
  @JointRank.own_neg_rank_exact

theorem product_table_rank_one : JointRank.rank2 JointRank.table_own_neg = 1 := by decide

-- OWE-3382

theorem ordered_splits_pos_unit_size : type_of% @OrderedSplits.pos_unit_size :=
  @OrderedSplits.pos_unit_size

theorem ordered_splits_pos_splits_valid : type_of% @OrderedSplits.pos_splits_valid :=
  @OrderedSplits.pos_splits_valid

theorem ordered_splits_pos_sequential_exact : type_of% @OrderedSplits.pos_sequential_exact :=
  @OrderedSplits.pos_sequential_exact

theorem ordered_splits_pos_reverse_exact : type_of% @OrderedSplits.pos_reverse_exact :=
  @OrderedSplits.pos_reverse_exact

theorem ordered_splits_pos_conditionals_exact : type_of% @OrderedSplits.pos_conditionals_exact :=
  @OrderedSplits.pos_conditionals_exact

-- OWE-3384

theorem side_reduction_pos_reduced_exact : type_of% @SideReduction.pos_reduced_exact :=
  @SideReduction.pos_reduced_exact

theorem side_reduction_pos_trace_one : type_of% @SideReduction.pos_trace_one :=
  @SideReduction.pos_trace_one

theorem side_reduction_pos_nonnegative : type_of% @SideReduction.pos_nonnegative :=
  @SideReduction.pos_nonnegative

-- OWE-3385

theorem split_weights_pos_unit_size : type_of% @SplitWeights.pos_unit_size :=
  @SplitWeights.pos_unit_size

theorem split_weights_pos_split_members : type_of% @SplitWeights.pos_split_members :=
  @SplitWeights.pos_split_members

theorem split_weights_pos_complete : type_of% @SplitWeights.pos_complete :=
  @SplitWeights.pos_complete

theorem split_weights_pos_weights_exact : type_of% @SplitWeights.pos_weights_exact :=
  @SplitWeights.pos_weights_exact

-- OWE-3386

theorem square_one_pos_self_mirrored : type_of% @SquareOne.pos_self_mirrored :=
  @SquareOne.pos_self_mirrored

theorem square_one_pos_square_one : type_of% @SquareOne.pos_square_one :=
  @SquareOne.pos_square_one

theorem square_one_pos_split_members : type_of% @SquareOne.pos_split_members :=
  @SquareOne.pos_split_members

theorem square_one_pos_complete : type_of% @SquareOne.pos_complete :=
  @SquareOne.pos_complete

theorem square_one_pos_spectral : type_of% @SquareOne.pos_spectral :=
  @SquareOne.pos_spectral

theorem square_one_own_neg_real_split : type_of% @SquareOne.own_neg_real_split :=
  @SquareOne.own_neg_real_split

end Reasoning.ExactMeasurementTables
