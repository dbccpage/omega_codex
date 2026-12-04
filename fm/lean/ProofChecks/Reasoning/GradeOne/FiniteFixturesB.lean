import MirrorPairs
import NamedFrames
import OrderedLog
import OutwardBounds
import OverlapChoices
import PatchedViews
import ReindexedFibres
import RimCochains
import SameBackground
import ScaleSteps
import ScopeFence

namespace Reasoning.GradeOne.FiniteFixturesB

-- OWE-4524
theorem MirrorPairsVerdicts :
    (type_of% @_root_.MirrorPairs.pos_sum_exact) ∧
    (type_of% @_root_.MirrorPairs.pos_product_exact) ∧
    (type_of% @_root_.MirrorPairs.pos_mirrors_exact) ∧
    (type_of% @_root_.MirrorPairs.own_neg_sum_exact) ∧
    (type_of% @_root_.MirrorPairs.own_neg_product_exact) ∧
    (type_of% @_root_.MirrorPairs.own_neg_mirrors_exact) ∧
    (type_of% @_root_.MirrorPairs.near_sum_sum_exact) ∧
    (type_of% @_root_.MirrorPairs.near_sum_product_exact) ∧
    (type_of% @_root_.MirrorPairs.near_sum_mirrors_exact) ∧
    (type_of% @_root_.MirrorPairs.near_mirror_sum_exact) ∧
    (type_of% @_root_.MirrorPairs.near_mirror_product_exact) ∧
    (type_of% @_root_.MirrorPairs.near_mirror_mirrors_exact) ∧
    (type_of% @_root_.MirrorPairs.mut_sum_exact) ∧
    (type_of% @_root_.MirrorPairs.mut_product_exact) ∧
    (type_of% @_root_.MirrorPairs.mut_mirrors_exact) :=
  ⟨@_root_.MirrorPairs.pos_sum_exact,
   @_root_.MirrorPairs.pos_product_exact,
   @_root_.MirrorPairs.pos_mirrors_exact,
   @_root_.MirrorPairs.own_neg_sum_exact,
   @_root_.MirrorPairs.own_neg_product_exact,
   @_root_.MirrorPairs.own_neg_mirrors_exact,
   @_root_.MirrorPairs.near_sum_sum_exact,
   @_root_.MirrorPairs.near_sum_product_exact,
   @_root_.MirrorPairs.near_sum_mirrors_exact,
   @_root_.MirrorPairs.near_mirror_sum_exact,
   @_root_.MirrorPairs.near_mirror_product_exact,
   @_root_.MirrorPairs.near_mirror_mirrors_exact,
   @_root_.MirrorPairs.mut_sum_exact,
   @_root_.MirrorPairs.mut_product_exact,
   @_root_.MirrorPairs.mut_mirrors_exact⟩

-- OWE-4525
theorem NamedFramesVerdicts :
    (type_of% @_root_.NamedFrames.pos_frames_size_keeping) ∧
    (type_of% @_root_.NamedFrames.pos_unit_coordinates) ∧
    (type_of% @_root_.NamedFrames.pos_row_exact) ∧
    (type_of% @_root_.NamedFrames.near_frame_frames_size_keeping) ∧
    (type_of% @_root_.NamedFrames.near_frame_unit_coordinates) ∧
    (type_of% @_root_.NamedFrames.near_frame_row_exact) ∧
    (type_of% @_root_.NamedFrames.near_unit_frames_size_keeping) ∧
    (type_of% @_root_.NamedFrames.near_unit_unit_coordinates) ∧
    (type_of% @_root_.NamedFrames.near_unit_row_exact) ∧
    (type_of% @_root_.NamedFrames.near_other_frame_frames_size_keeping) ∧
    (type_of% @_root_.NamedFrames.near_other_frame_unit_coordinates) ∧
    (type_of% @_root_.NamedFrames.near_other_frame_row_exact) ∧
    (type_of% @_root_.NamedFrames.mut_frames_size_keeping) ∧
    (type_of% @_root_.NamedFrames.mut_unit_coordinates) ∧
    (type_of% @_root_.NamedFrames.mut_row_exact) :=
  ⟨@_root_.NamedFrames.pos_frames_size_keeping,
   @_root_.NamedFrames.pos_unit_coordinates,
   @_root_.NamedFrames.pos_row_exact,
   @_root_.NamedFrames.near_frame_frames_size_keeping,
   @_root_.NamedFrames.near_frame_unit_coordinates,
   @_root_.NamedFrames.near_frame_row_exact,
   @_root_.NamedFrames.near_unit_frames_size_keeping,
   @_root_.NamedFrames.near_unit_unit_coordinates,
   @_root_.NamedFrames.near_unit_row_exact,
   @_root_.NamedFrames.near_other_frame_frames_size_keeping,
   @_root_.NamedFrames.near_other_frame_unit_coordinates,
   @_root_.NamedFrames.near_other_frame_row_exact,
   @_root_.NamedFrames.mut_frames_size_keeping,
   @_root_.NamedFrames.mut_unit_coordinates,
   @_root_.NamedFrames.mut_row_exact⟩

-- OWE-4526
theorem OrderedLogVerdicts :
    (type_of% @_root_.OrderedLog.pos_parents_earlier) ∧
    (type_of% @_root_.OrderedLog.pos_clocks_rise) ∧
    (type_of% @_root_.OrderedLog.pos_node_order) ∧
    (type_of% @_root_.OrderedLog.own_neg_parents_earlier) ∧
    (type_of% @_root_.OrderedLog.own_neg_clocks_rise) ∧
    (type_of% @_root_.OrderedLog.own_neg_node_order) ∧
    (type_of% @_root_.OrderedLog.near_future_parents_earlier) ∧
    (type_of% @_root_.OrderedLog.near_future_clocks_rise) ∧
    (type_of% @_root_.OrderedLog.near_future_node_order) ∧
    (type_of% @_root_.OrderedLog.near_clock_parents_earlier) ∧
    (type_of% @_root_.OrderedLog.near_clock_clocks_rise) ∧
    (type_of% @_root_.OrderedLog.near_clock_node_order) ∧
    (type_of% @_root_.OrderedLog.near_node_parents_earlier) ∧
    (type_of% @_root_.OrderedLog.near_node_clocks_rise) ∧
    (type_of% @_root_.OrderedLog.near_node_node_order) ∧
    (type_of% @_root_.OrderedLog.mut_parents_earlier) ∧
    (type_of% @_root_.OrderedLog.mut_clocks_rise) ∧
    (type_of% @_root_.OrderedLog.mut_node_order) :=
  ⟨@_root_.OrderedLog.pos_parents_earlier,
   @_root_.OrderedLog.pos_clocks_rise,
   @_root_.OrderedLog.pos_node_order,
   @_root_.OrderedLog.own_neg_parents_earlier,
   @_root_.OrderedLog.own_neg_clocks_rise,
   @_root_.OrderedLog.own_neg_node_order,
   @_root_.OrderedLog.near_future_parents_earlier,
   @_root_.OrderedLog.near_future_clocks_rise,
   @_root_.OrderedLog.near_future_node_order,
   @_root_.OrderedLog.near_clock_parents_earlier,
   @_root_.OrderedLog.near_clock_clocks_rise,
   @_root_.OrderedLog.near_clock_node_order,
   @_root_.OrderedLog.near_node_parents_earlier,
   @_root_.OrderedLog.near_node_clocks_rise,
   @_root_.OrderedLog.near_node_node_order,
   @_root_.OrderedLog.mut_parents_earlier,
   @_root_.OrderedLog.mut_clocks_rise,
   @_root_.OrderedLog.mut_node_order⟩

-- OWE-4527
theorem OutwardBoundsVerdicts :
    (type_of% @_root_.OutwardBounds.pos_bounds_ordered) ∧
    (type_of% @_root_.OutwardBounds.pos_divisors_clear) ∧
    (type_of% @_root_.OutwardBounds.pos_enclosed) ∧
    (type_of% @_root_.OutwardBounds.pos_on_grid) ∧
    (type_of% @_root_.OutwardBounds.near_empty_bounds_ordered) ∧
    (type_of% @_root_.OutwardBounds.near_empty_divisors_clear) ∧
    (type_of% @_root_.OutwardBounds.near_empty_enclosed) ∧
    (type_of% @_root_.OutwardBounds.near_empty_on_grid) ∧
    (type_of% @_root_.OutwardBounds.near_divisor_bounds_ordered) ∧
    (type_of% @_root_.OutwardBounds.near_divisor_divisors_clear) ∧
    (type_of% @_root_.OutwardBounds.near_divisor_enclosed) ∧
    (type_of% @_root_.OutwardBounds.near_divisor_on_grid) ∧
    (type_of% @_root_.OutwardBounds.near_offgrid_bounds_ordered) ∧
    (type_of% @_root_.OutwardBounds.near_offgrid_divisors_clear) ∧
    (type_of% @_root_.OutwardBounds.near_offgrid_enclosed) ∧
    (type_of% @_root_.OutwardBounds.near_offgrid_on_grid) ∧
    (type_of% @_root_.OutwardBounds.mut_bounds_ordered) ∧
    (type_of% @_root_.OutwardBounds.mut_divisors_clear) ∧
    (type_of% @_root_.OutwardBounds.mut_enclosed) ∧
    (type_of% @_root_.OutwardBounds.mut_on_grid) :=
  ⟨@_root_.OutwardBounds.pos_bounds_ordered,
   @_root_.OutwardBounds.pos_divisors_clear,
   @_root_.OutwardBounds.pos_enclosed,
   @_root_.OutwardBounds.pos_on_grid,
   @_root_.OutwardBounds.near_empty_bounds_ordered,
   @_root_.OutwardBounds.near_empty_divisors_clear,
   @_root_.OutwardBounds.near_empty_enclosed,
   @_root_.OutwardBounds.near_empty_on_grid,
   @_root_.OutwardBounds.near_divisor_bounds_ordered,
   @_root_.OutwardBounds.near_divisor_divisors_clear,
   @_root_.OutwardBounds.near_divisor_enclosed,
   @_root_.OutwardBounds.near_divisor_on_grid,
   @_root_.OutwardBounds.near_offgrid_bounds_ordered,
   @_root_.OutwardBounds.near_offgrid_divisors_clear,
   @_root_.OutwardBounds.near_offgrid_enclosed,
   @_root_.OutwardBounds.near_offgrid_on_grid,
   @_root_.OutwardBounds.mut_bounds_ordered,
   @_root_.OutwardBounds.mut_divisors_clear,
   @_root_.OutwardBounds.mut_enclosed,
   @_root_.OutwardBounds.mut_on_grid⟩

-- OWE-4528
theorem OverlapChoicesVerdicts :
    (type_of% @_root_.OverlapChoices.pos_local_rules) ∧
    (type_of% @_root_.OverlapChoices.pos_overlaps_agree) ∧
    (type_of% @_root_.OverlapChoices.own_neg_local_rules) ∧
    (type_of% @_root_.OverlapChoices.own_neg_overlaps_agree) ∧
    (type_of% @_root_.OverlapChoices.near_rule_local_rules) ∧
    (type_of% @_root_.OverlapChoices.near_rule_overlaps_agree) ∧
    (type_of% @_root_.OverlapChoices.near_unruled_local_rules) ∧
    (type_of% @_root_.OverlapChoices.near_unruled_overlaps_agree) ∧
    (type_of% @_root_.OverlapChoices.mut_local_rules) ∧
    (type_of% @_root_.OverlapChoices.mut_overlaps_agree) :=
  ⟨@_root_.OverlapChoices.pos_local_rules,
   @_root_.OverlapChoices.pos_overlaps_agree,
   @_root_.OverlapChoices.own_neg_local_rules,
   @_root_.OverlapChoices.own_neg_overlaps_agree,
   @_root_.OverlapChoices.near_rule_local_rules,
   @_root_.OverlapChoices.near_rule_overlaps_agree,
   @_root_.OverlapChoices.near_unruled_local_rules,
   @_root_.OverlapChoices.near_unruled_overlaps_agree,
   @_root_.OverlapChoices.mut_local_rules,
   @_root_.OverlapChoices.mut_overlaps_agree⟩

-- OWE-4529
theorem PatchedViewsVerdicts :
    (type_of% @_root_.PatchedViews.pos_deletions_recorded) ∧
    (type_of% @_root_.PatchedViews.pos_delta_exact) ∧
    (type_of% @_root_.PatchedViews.near_unexplained_deletions_recorded) ∧
    (type_of% @_root_.PatchedViews.near_unexplained_delta_exact) ∧
    (type_of% @_root_.PatchedViews.near_omitted_deletions_recorded) ∧
    (type_of% @_root_.PatchedViews.near_omitted_delta_exact) ∧
    (type_of% @_root_.PatchedViews.near_duplicate_deletions_recorded) ∧
    (type_of% @_root_.PatchedViews.near_duplicate_delta_exact) :=
  ⟨@_root_.PatchedViews.pos_deletions_recorded,
   @_root_.PatchedViews.pos_delta_exact,
   @_root_.PatchedViews.near_unexplained_deletions_recorded,
   @_root_.PatchedViews.near_unexplained_delta_exact,
   @_root_.PatchedViews.near_omitted_deletions_recorded,
   @_root_.PatchedViews.near_omitted_delta_exact,
   @_root_.PatchedViews.near_duplicate_deletions_recorded,
   @_root_.PatchedViews.near_duplicate_delta_exact⟩

-- OWE-4530
theorem ReindexedFibresVerdicts :
    (type_of% @_root_.ReindexedFibres.pos_base_closed) ∧
    (type_of% @_root_.ReindexedFibres.near_unclosed_base_closed) :=
  ⟨@_root_.ReindexedFibres.pos_base_closed,
   @_root_.ReindexedFibres.near_unclosed_base_closed⟩

-- OWE-4531
theorem RimCochainsVerdicts :
    (type_of% @_root_.RimCochains.pos_complex_ok) ∧
    (type_of% @_root_.RimCochains.pos_nilpotent) ∧
    (type_of% @_root_.RimCochains.pos_incidence_exact) ∧
    (type_of% @_root_.RimCochains.pos_rim_exact) ∧
    (type_of% @_root_.RimCochains.pos_relative_exact) ∧
    (type_of% @_root_.RimCochains.own_neg_complex_ok) ∧
    (type_of% @_root_.RimCochains.own_neg_nilpotent) ∧
    (type_of% @_root_.RimCochains.own_neg_incidence_exact) ∧
    (type_of% @_root_.RimCochains.own_neg_rim_exact) ∧
    (type_of% @_root_.RimCochains.own_neg_relative_exact) ∧
    (type_of% @_root_.RimCochains.near_tables_complex_ok) ∧
    (type_of% @_root_.RimCochains.near_tables_nilpotent) ∧
    (type_of% @_root_.RimCochains.near_tables_incidence_exact) ∧
    (type_of% @_root_.RimCochains.near_tables_rim_exact) ∧
    (type_of% @_root_.RimCochains.near_tables_relative_exact) ∧
    (type_of% @_root_.RimCochains.near_complex_complex_ok) ∧
    (type_of% @_root_.RimCochains.near_complex_nilpotent) ∧
    (type_of% @_root_.RimCochains.near_complex_incidence_exact) ∧
    (type_of% @_root_.RimCochains.near_complex_rim_exact) ∧
    (type_of% @_root_.RimCochains.near_complex_relative_exact) ∧
    (type_of% @_root_.RimCochains.near_nil_complex_ok) ∧
    (type_of% @_root_.RimCochains.near_nil_nilpotent) ∧
    (type_of% @_root_.RimCochains.near_nil_incidence_exact) ∧
    (type_of% @_root_.RimCochains.near_nil_rim_exact) ∧
    (type_of% @_root_.RimCochains.near_nil_relative_exact) ∧
    (type_of% @_root_.RimCochains.mut_complex_ok) ∧
    (type_of% @_root_.RimCochains.mut_nilpotent) ∧
    (type_of% @_root_.RimCochains.mut_incidence_exact) ∧
    (type_of% @_root_.RimCochains.mut_rim_exact) ∧
    (type_of% @_root_.RimCochains.mut_relative_exact) :=
  ⟨@_root_.RimCochains.pos_complex_ok,
   @_root_.RimCochains.pos_nilpotent,
   @_root_.RimCochains.pos_incidence_exact,
   @_root_.RimCochains.pos_rim_exact,
   @_root_.RimCochains.pos_relative_exact,
   @_root_.RimCochains.own_neg_complex_ok,
   @_root_.RimCochains.own_neg_nilpotent,
   @_root_.RimCochains.own_neg_incidence_exact,
   @_root_.RimCochains.own_neg_rim_exact,
   @_root_.RimCochains.own_neg_relative_exact,
   @_root_.RimCochains.near_tables_complex_ok,
   @_root_.RimCochains.near_tables_nilpotent,
   @_root_.RimCochains.near_tables_incidence_exact,
   @_root_.RimCochains.near_tables_rim_exact,
   @_root_.RimCochains.near_tables_relative_exact,
   @_root_.RimCochains.near_complex_complex_ok,
   @_root_.RimCochains.near_complex_nilpotent,
   @_root_.RimCochains.near_complex_incidence_exact,
   @_root_.RimCochains.near_complex_rim_exact,
   @_root_.RimCochains.near_complex_relative_exact,
   @_root_.RimCochains.near_nil_complex_ok,
   @_root_.RimCochains.near_nil_nilpotent,
   @_root_.RimCochains.near_nil_incidence_exact,
   @_root_.RimCochains.near_nil_rim_exact,
   @_root_.RimCochains.near_nil_relative_exact,
   @_root_.RimCochains.mut_complex_ok,
   @_root_.RimCochains.mut_nilpotent,
   @_root_.RimCochains.mut_incidence_exact,
   @_root_.RimCochains.mut_rim_exact,
   @_root_.RimCochains.mut_relative_exact⟩

-- OWE-4532
theorem SameBackgroundVerdicts :
    (type_of% @_root_.SameBackground.pos_same_background) ∧
    (type_of% @_root_.SameBackground.pos_abduction_exact) ∧
    (type_of% @_root_.SameBackground.pos_answer_exact) ∧
    (type_of% @_root_.SameBackground.own_neg_same_background) ∧
    (type_of% @_root_.SameBackground.own_neg_abduction_exact) ∧
    (type_of% @_root_.SameBackground.own_neg_answer_exact) ∧
    (type_of% @_root_.SameBackground.near_abduction_same_background) ∧
    (type_of% @_root_.SameBackground.near_abduction_abduction_exact) ∧
    (type_of% @_root_.SameBackground.near_abduction_answer_exact) ∧
    (type_of% @_root_.SameBackground.mut_same_background) ∧
    (type_of% @_root_.SameBackground.mut_abduction_exact) ∧
    (type_of% @_root_.SameBackground.mut_answer_exact) :=
  ⟨@_root_.SameBackground.pos_same_background,
   @_root_.SameBackground.pos_abduction_exact,
   @_root_.SameBackground.pos_answer_exact,
   @_root_.SameBackground.own_neg_same_background,
   @_root_.SameBackground.own_neg_abduction_exact,
   @_root_.SameBackground.own_neg_answer_exact,
   @_root_.SameBackground.near_abduction_same_background,
   @_root_.SameBackground.near_abduction_abduction_exact,
   @_root_.SameBackground.near_abduction_answer_exact,
   @_root_.SameBackground.mut_same_background,
   @_root_.SameBackground.mut_abduction_exact,
   @_root_.SameBackground.mut_answer_exact⟩

-- OWE-4533
theorem ScaleStepsVerdicts :
    (type_of% @_root_.ScaleSteps.pos_composite_maps) ∧
    (type_of% @_root_.ScaleSteps.pos_bounds_hold) ∧
    (type_of% @_root_.ScaleSteps.pos_bounds_composed) ∧
    (type_of% @_root_.ScaleSteps.near_composite_composite_maps) ∧
    (type_of% @_root_.ScaleSteps.near_composite_bounds_hold) ∧
    (type_of% @_root_.ScaleSteps.near_composite_bounds_composed) ∧
    (type_of% @_root_.ScaleSteps.near_small_composite_maps) ∧
    (type_of% @_root_.ScaleSteps.near_small_bounds_hold) ∧
    (type_of% @_root_.ScaleSteps.near_small_bounds_composed) ∧
    (type_of% @_root_.ScaleSteps.near_loose_composite_maps) ∧
    (type_of% @_root_.ScaleSteps.near_loose_bounds_hold) ∧
    (type_of% @_root_.ScaleSteps.near_loose_bounds_composed) ∧
    (type_of% @_root_.ScaleSteps.mut_composite_maps) ∧
    (type_of% @_root_.ScaleSteps.mut_bounds_hold) ∧
    (type_of% @_root_.ScaleSteps.mut_bounds_composed) :=
  ⟨@_root_.ScaleSteps.pos_composite_maps,
   @_root_.ScaleSteps.pos_bounds_hold,
   @_root_.ScaleSteps.pos_bounds_composed,
   @_root_.ScaleSteps.near_composite_composite_maps,
   @_root_.ScaleSteps.near_composite_bounds_hold,
   @_root_.ScaleSteps.near_composite_bounds_composed,
   @_root_.ScaleSteps.near_small_composite_maps,
   @_root_.ScaleSteps.near_small_bounds_hold,
   @_root_.ScaleSteps.near_small_bounds_composed,
   @_root_.ScaleSteps.near_loose_composite_maps,
   @_root_.ScaleSteps.near_loose_bounds_hold,
   @_root_.ScaleSteps.near_loose_bounds_composed,
   @_root_.ScaleSteps.mut_composite_maps,
   @_root_.ScaleSteps.mut_bounds_hold,
   @_root_.ScaleSteps.mut_bounds_composed⟩

-- OWE-4534
theorem ScopeFenceVerdicts :
    (type_of% @_root_.ScopeFence.pos_determinant) ∧
    (type_of% @_root_.ScopeFence.pos_vanishes) ∧
    (type_of% @_root_.ScopeFence.near_value_determinant) ∧
    (type_of% @_root_.ScopeFence.near_value_vanishes) :=
  ⟨@_root_.ScopeFence.pos_determinant,
   @_root_.ScopeFence.pos_vanishes,
   @_root_.ScopeFence.near_value_determinant,
   @_root_.ScopeFence.near_value_vanishes⟩

end Reasoning.GradeOne.FiniteFixturesB
