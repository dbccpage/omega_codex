import TowerZeta

namespace Reasoning.GradeOne.TowerCoordinates

-- OWE-4271
theorem positive_delta_tower_symbol_game_index_iff_first_coordinate_two_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.positive_delta_tower_symbol_game_index_iff_first_coordinate_two) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.delta_tower_first_coordinate_injective) :=
  ⟨@_root_.SnSymbolGameAndPackets.positive_delta_tower_symbol_game_index_iff_first_coordinate_two,
   @_root_.SnSymbolGameAndPackets.delta_tower_first_coordinate_injective⟩

-- OWE-4272
theorem rh_source_claim_alone_not_admissible_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.rh_source_claim_alone_not_admissible) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.finite_zeta_shadow_forgets_continuum_source) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.finite_zeta_shadow_forgets_delta_two_status) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.rh_source_name_forgets_delta_two_status) :=
  ⟨@_root_.SnSymbolGameAndPackets.rh_source_claim_alone_not_admissible,
   @_root_.SnSymbolGameAndPackets.finite_zeta_shadow_forgets_continuum_source,
   @_root_.SnSymbolGameAndPackets.finite_zeta_shadow_forgets_delta_two_status,
   @_root_.SnSymbolGameAndPackets.rh_source_name_forgets_delta_two_status⟩

-- OWE-4273
theorem positive_tower_family_bridge_index_collision_blocks_target_decode_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.positive_tower_family_bridge_index_collision_blocks_target_decode) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.positive_tower_finite_zeta_bridge_collision_blocks_target_decode) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.tower_family_bridge_delta_shadow_collision_blocks_target_decode) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.tower_family_bridge_augmented_collision_blocks_target_decode) :=
  ⟨@_root_.SnSymbolGameAndPackets.positive_tower_family_bridge_index_collision_blocks_target_decode,
   @_root_.SnSymbolGameAndPackets.positive_tower_finite_zeta_bridge_collision_blocks_target_decode,
   @_root_.SnSymbolGameAndPackets.tower_family_bridge_delta_shadow_collision_blocks_target_decode,
   @_root_.SnSymbolGameAndPackets.tower_family_bridge_augmented_collision_blocks_target_decode⟩

-- OWE-4274
theorem tower_step_law_laws :
    (type_of% @_root_.SnSymbolGameAndPackets.tower_step_law) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.positive_delta_step_strict) ∧
    (type_of% @_root_.SnSymbolGameAndPackets.positive_delta_no_terminal_coordinate) :=
  ⟨@_root_.SnSymbolGameAndPackets.tower_step_law,
   @_root_.SnSymbolGameAndPackets.positive_delta_step_strict,
   @_root_.SnSymbolGameAndPackets.positive_delta_no_terminal_coordinate⟩

end Reasoning.GradeOne.TowerCoordinates
