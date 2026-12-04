import Imported.LegacyTopLevel.ShadowBoundary

namespace Reasoning.GradeOne.ShadowReadouts

-- OWE-4385
theorem fiber_equivalent_shadow_invariant_iff_laws :
    (type_of% @_root_.SnPacketGame.fiber_equivalent_shadow_invariant_iff) ∧
    (type_of% @_root_.SnPacketGame.mutually_decodable_factorization_iff) ∧
    (type_of% @_root_.SnPacketGame.fiber_equivalent_quotient_descent_iff) ∧
    (type_of% @_root_.SnPacketGame.mutually_decodable_no_factorization_iff) :=
  ⟨@_root_.SnPacketGame.fiber_equivalent_shadow_invariant_iff,
   @_root_.SnPacketGame.mutually_decodable_factorization_iff,
   @_root_.SnPacketGame.fiber_equivalent_quotient_descent_iff,
   @_root_.SnPacketGame.mutually_decodable_no_factorization_iff⟩

-- OWE-4386
theorem injective_encoding_implies_target_image_injective_laws :
    (type_of% @_root_.SnPacketGame.injective_encoding_implies_target_image_injective) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_encoded_target_fibers) ∧
    (type_of% @_root_.SnPacketGame.encoded_target_fiber_equivalence_implies_target_image_injective) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_iff_encoded_target_fiber_equivalence) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_preserves_target_distinction) ∧
    (type_of% @_root_.SnPacketGame.encoded_collision_on_distinct_targets_blocks_target_image_injective) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_preserves_downstream_shadow_invariant) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_preserves_downstream_quotient_descent) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_composition) ∧
    (type_of% @_root_.SnPacketGame.composed_target_image_injective_implies_first) ∧
    (type_of% @_root_.SnPacketGame.composed_target_image_injective_implies_second_on_first_image) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_composition_iff) ∧
    (type_of% @_root_.SnPacketGame.unsafe_first_stage_blocks_composed_target_image_injective) ∧
    (type_of% @_root_.SnPacketGame.unsafe_second_stage_blocks_composed_target_image_injective) :=
  ⟨@_root_.SnPacketGame.injective_encoding_implies_target_image_injective,
   @_root_.SnPacketGame.target_image_injective_encoded_target_fibers,
   @_root_.SnPacketGame.encoded_target_fiber_equivalence_implies_target_image_injective,
   @_root_.SnPacketGame.target_image_injective_iff_encoded_target_fiber_equivalence,
   @_root_.SnPacketGame.target_image_injective_preserves_target_distinction,
   @_root_.SnPacketGame.encoded_collision_on_distinct_targets_blocks_target_image_injective,
   @_root_.SnPacketGame.target_image_injective_preserves_downstream_shadow_invariant,
   @_root_.SnPacketGame.target_image_injective_preserves_downstream_quotient_descent,
   @_root_.SnPacketGame.target_image_injective_composition,
   @_root_.SnPacketGame.composed_target_image_injective_implies_first,
   @_root_.SnPacketGame.composed_target_image_injective_implies_second_on_first_image,
   @_root_.SnPacketGame.target_image_injective_composition_iff,
   @_root_.SnPacketGame.unsafe_first_stage_blocks_composed_target_image_injective,
   @_root_.SnPacketGame.unsafe_second_stage_blocks_composed_target_image_injective⟩

-- OWE-4387
theorem pair_target_image_injective_iff_joint_laws :
    (type_of% @_root_.SnPacketGame.pair_target_image_injective_iff_joint) ∧
    (type_of% @_root_.SnPacketGame.left_target_image_injective_implies_joint) ∧
    (type_of% @_root_.SnPacketGame.right_target_image_injective_implies_joint) ∧
    (type_of% @_root_.SnPacketGame.left_target_image_injective_implies_pair_safe) ∧
    (type_of% @_root_.SnPacketGame.right_target_image_injective_implies_pair_safe) ∧
    (type_of% @_root_.SnPacketGame.joint_encoded_collision_on_distinct_targets_blocks_pair_safe) ∧
    (type_of% @_root_.SnPacketGame.pair_safe_blocks_joint_encoded_collision) :=
  ⟨@_root_.SnPacketGame.pair_target_image_injective_iff_joint,
   @_root_.SnPacketGame.left_target_image_injective_implies_joint,
   @_root_.SnPacketGame.right_target_image_injective_implies_joint,
   @_root_.SnPacketGame.left_target_image_injective_implies_pair_safe,
   @_root_.SnPacketGame.right_target_image_injective_implies_pair_safe,
   @_root_.SnPacketGame.joint_encoded_collision_on_distinct_targets_blocks_pair_safe,
   @_root_.SnPacketGame.pair_safe_blocks_joint_encoded_collision⟩

-- OWE-4388
theorem target_encoding_preserves_shadow_invariant_laws :
    (type_of% @_root_.SnPacketGame.target_encoding_preserves_shadow_invariant) ∧
    (type_of% @_root_.SnPacketGame.injective_target_encoding_reflects_shadow_invariant) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_reflects_shadow_invariant) ∧
    (type_of% @_root_.SnPacketGame.injective_target_encoding_shadow_invariant_iff) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_shadow_invariant_iff) ∧
    (type_of% @_root_.SnPacketGame.target_encoding_preserves_quotient_descent) ∧
    (type_of% @_root_.SnPacketGame.injective_target_encoding_reflects_quotient_descent) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_reflects_quotient_descent) ∧
    (type_of% @_root_.SnPacketGame.injective_target_encoding_quotient_descent_iff) ∧
    (type_of% @_root_.SnPacketGame.target_image_injective_quotient_descent_iff) ∧
    (type_of% @_root_.SnPacketGame.encoded_invariant_on_target_collision_forces_noninjective) ∧
    (type_of% @_root_.SnPacketGame.encoded_quotient_descent_on_target_collision_forces_noninjective) :=
  ⟨@_root_.SnPacketGame.target_encoding_preserves_shadow_invariant,
   @_root_.SnPacketGame.injective_target_encoding_reflects_shadow_invariant,
   @_root_.SnPacketGame.target_image_injective_reflects_shadow_invariant,
   @_root_.SnPacketGame.injective_target_encoding_shadow_invariant_iff,
   @_root_.SnPacketGame.target_image_injective_shadow_invariant_iff,
   @_root_.SnPacketGame.target_encoding_preserves_quotient_descent,
   @_root_.SnPacketGame.injective_target_encoding_reflects_quotient_descent,
   @_root_.SnPacketGame.target_image_injective_reflects_quotient_descent,
   @_root_.SnPacketGame.injective_target_encoding_quotient_descent_iff,
   @_root_.SnPacketGame.target_image_injective_quotient_descent_iff,
   @_root_.SnPacketGame.encoded_invariant_on_target_collision_forces_noninjective,
   @_root_.SnPacketGame.encoded_quotient_descent_on_target_collision_forces_noninjective⟩

-- OWE-4389
theorem nonseparating_bridge_cannot_decode_target_laws :
    (type_of% @_root_.SnPacketGame.nonseparating_bridge_cannot_decode_target) ∧
    (type_of% @_root_.SnPacketGame.packet_shape_forgetfulness_is_shadow_collision) ∧
    (type_of% @_root_.SnPacketGame.local_pass_shadow_forgets_global_green) ∧
    (type_of% @_root_.SnPacketGame.finite_zeta_source_forgetfulness_is_shadow_collision) ∧
    (type_of% @_root_.SnPacketGame.finite_zeta_delta_forgetfulness_is_shadow_collision) ∧
    (type_of% @_root_.SnPacketGame.rh_source_name_forgetfulness_is_shadow_collision) ∧
    (type_of% @_root_.SnPacketGame.rh_delta_bridge_must_separate_delta_worlds) :=
  ⟨@_root_.SnPacketGame.nonseparating_bridge_cannot_decode_target,
   @_root_.SnPacketGame.packet_shape_forgetfulness_is_shadow_collision,
   @_root_.SnPacketGame.local_pass_shadow_forgets_global_green,
   @_root_.SnPacketGame.finite_zeta_source_forgetfulness_is_shadow_collision,
   @_root_.SnPacketGame.finite_zeta_delta_forgetfulness_is_shadow_collision,
   @_root_.SnPacketGame.rh_source_name_forgetfulness_is_shadow_collision,
   @_root_.SnPacketGame.rh_delta_bridge_must_separate_delta_worlds⟩

end Reasoning.GradeOne.ShadowReadouts
