import ConcreteHintDPO
import ConcretePromptRewrite
import ExplicitInputAction
import GateIdeal
import PlanarTree
import ProtectedRewrite
import SlotSelection
import SymmetricGateQuotient

namespace Reasoning.GradeOne.TreeOperations

-- OWE-4551
theorem comp_identity_laws :
    (type_of% @_root_.Woland.ConcreteHintDPO.Hom.comp_identity) ∧
    (type_of% @_root_.Woland.ConcreteHintDPO.Hom.identity_comp) ∧
    (type_of% @_root_.Woland.ConcreteHintDPO.Hom.comp_assoc) ∧
    (type_of% @_root_.Woland.ConcreteHintDPO.Hom.injective_left_cancel) :=
  ⟨@_root_.Woland.ConcreteHintDPO.Hom.comp_identity,
   @_root_.Woland.ConcreteHintDPO.Hom.identity_comp,
   @_root_.Woland.ConcreteHintDPO.Hom.comp_assoc,
   @_root_.Woland.ConcreteHintDPO.Hom.injective_left_cancel⟩

-- OWE-4552
theorem root_match_injective_laws :
    (type_of% @_root_.Woland.ConcreteHintDPO.root_match_injective) ∧
    (type_of% @_root_.Woland.ConcreteHintDPO.host_inclusion_injective) ∧
    (type_of% @_root_.Woland.ConcreteHintDPO.withFresh_injective) ∧
    (type_of% @_root_.Woland.ConcreteHintDPO.withFresh_coverage) :=
  ⟨@_root_.Woland.ConcreteHintDPO.root_match_injective,
   @_root_.Woland.ConcreteHintDPO.host_inclusion_injective,
   @_root_.Woland.ConcreteHintDPO.withFresh_injective,
   @_root_.Woland.ConcreteHintDPO.withFresh_coverage⟩

-- OWE-4553
theorem source_documents_preserved_laws :
    (type_of% @_root_.Woland.ConcreteHintDPO.source_documents_preserved) ∧
    (type_of% @_root_.Woland.ConcreteHintDPO.retained_attributes) :=
  ⟨@_root_.Woland.ConcreteHintDPO.source_documents_preserved,
   @_root_.Woland.ConcreteHintDPO.retained_attributes⟩

-- OWE-4554
theorem decode_render_laws :
    (type_of% @_root_.Woland.ConcretePromptRewrite.decode_render) ∧
    (type_of% @_root_.Woland.ConcretePromptRewrite.decode_sound) ∧
    (type_of% @_root_.Woland.ConcretePromptRewrite.render_injective) :=
  ⟨@_root_.Woland.ConcretePromptRewrite.decode_render,
   @_root_.Woland.ConcretePromptRewrite.decode_sound,
   @_root_.Woland.ConcretePromptRewrite.render_injective⟩

-- OWE-4555
theorem hint_sequences_preserve_boundary :
    (type_of% @_root_.Woland.ConcretePromptRewrite.hint_sequences_preserve_boundary) :=
  @_root_.Woland.ConcretePromptRewrite.hint_sequences_preserve_boundary

-- OWE-4556
theorem step_is_admitted_laws :
    (type_of% @_root_.Woland.ConcretePromptRewrite.step_is_admitted) ∧
    (type_of% @_root_.Woland.ConcretePromptRewrite.no_second_step) ∧
    (type_of% @_root_.Woland.ConcretePromptRewrite.hint_normal_after_step) :=
  ⟨@_root_.Woland.ConcretePromptRewrite.step_is_admitted,
   @_root_.Woland.ConcretePromptRewrite.no_second_step,
   @_root_.Woland.ConcretePromptRewrite.hint_normal_after_step⟩

-- OWE-4557
theorem comp_assoc_laws :
    (type_of% @_root_.Woland.InputAction.IndexEquiv.comp_assoc) ∧
    (type_of% @_root_.Woland.InputAction.IndexEquiv.comp_refl) ∧
    (type_of% @_root_.Woland.InputAction.IndexEquiv.refl_comp) ∧
    (type_of% @_root_.Woland.InputAction.IndexEquiv.comp_symm) ∧
    (type_of% @_root_.Woland.InputAction.IndexEquiv.symm_comp) :=
  ⟨@_root_.Woland.InputAction.IndexEquiv.comp_assoc,
   @_root_.Woland.InputAction.IndexEquiv.comp_refl,
   @_root_.Woland.InputAction.IndexEquiv.refl_comp,
   @_root_.Woland.InputAction.IndexEquiv.comp_symm,
   @_root_.Woland.InputAction.IndexEquiv.symm_comp⟩

-- OWE-4558
theorem repeated_colour_slots_remain_distinct_laws :
    (type_of% @_root_.Woland.InputAction.Controls.repeated_colour_slots_remain_distinct) ∧
    (type_of% @_root_.Woland.InputAction.Controls.nullary_graft_remaining_occurrence) :=
  ⟨@_root_.Woland.InputAction.Controls.repeated_colour_slots_remain_distinct,
   @_root_.Woland.InputAction.Controls.nullary_graft_remaining_occurrence⟩

-- OWE-4559
theorem identity_survives_laws :
    (type_of% @_root_.Woland.GateIdeal.identity_survives) ∧
    (type_of% @_root_.Woland.GateIdeal.repair_does_not_rewrite_rejection) :=
  ⟨@_root_.Woland.GateIdeal.identity_survives,
   @_root_.Woland.GateIdeal.repair_does_not_rewrite_rejection⟩

-- OWE-4564
theorem fill_rejected_iff :
    (type_of% @_root_.Woland.PlanarTree.Context.fill_rejected_iff) :=
  @_root_.Woland.PlanarTree.Context.fill_rejected_iff

-- OWE-4565
theorem repeated_colour_does_not_identify_slots_laws :
    (type_of% @_root_.Woland.PlanarTree.Controls.repeated_colour_does_not_identify_slots) ∧
    (type_of% @_root_.Woland.PlanarTree.Controls.both_repeated_colour_slots_wellTyped) ∧
    (type_of% @_root_.Woland.PlanarTree.Controls.nullary_substitution_retains_other_occurrence) ∧
    (type_of% @_root_.Woland.PlanarTree.Controls.nullary_disjoint_shift) :=
  ⟨@_root_.Woland.PlanarTree.Controls.repeated_colour_does_not_identify_slots,
   @_root_.Woland.PlanarTree.Controls.both_repeated_colour_slots_wellTyped,
   @_root_.Woland.PlanarTree.Controls.nullary_substitution_retains_other_occurrence,
   @_root_.Woland.PlanarTree.Controls.nullary_disjoint_shift⟩

-- OWE-4566
theorem reordered_slots_refused_laws :
    (type_of% @_root_.Woland.ProtectedRewrite.reordered_slots_refused) ∧
    (type_of% @_root_.Woland.ProtectedRewrite.added_protected_slot_refused) ∧
    (type_of% @_root_.Woland.ProtectedRewrite.changed_source_identity_refused) ∧
    (type_of% @_root_.Woland.ProtectedRewrite.changed_protected_bytes_refused) :=
  ⟨@_root_.Woland.ProtectedRewrite.reordered_slots_refused,
   @_root_.Woland.ProtectedRewrite.added_protected_slot_refused,
   @_root_.Woland.ProtectedRewrite.changed_source_identity_refused,
   @_root_.Woland.ProtectedRewrite.changed_protected_bytes_refused⟩

-- OWE-4567
theorem boundaryAccepted_iff_laws :
    (type_of% @_root_.Woland.ProtectedRewrite.boundaryAccepted_iff) ∧
    (type_of% @_root_.Woland.ProtectedRewrite.admitted_steps_preserve_boundary) :=
  ⟨@_root_.Woland.ProtectedRewrite.boundaryAccepted_iff,
   @_root_.Woland.ProtectedRewrite.admitted_steps_preserve_boundary⟩

-- OWE-4568
theorem select_nested_index_laws :
    (type_of% @_root_.Woland.PlanarTree.Tree.select_nested_index) ∧
    (type_of% @_root_.Woland.PlanarTree.Fork.select_disjoint_reindexed) :=
  ⟨@_root_.Woland.PlanarTree.Tree.select_nested_index,
   @_root_.Woland.PlanarTree.Fork.select_disjoint_reindexed⟩

-- OWE-4569
theorem typed_quotient_identity_survives_laws :
    (type_of% @_root_.Woland.PlanarTree.typed_quotient_identity_survives) ∧
    (type_of% @_root_.Woland.PlanarTree.TypedTree.right_identity_tree) ∧
    (type_of% @_root_.Woland.PlanarTree.TypedTree.left_identity_tree) :=
  ⟨@_root_.Woland.PlanarTree.typed_quotient_identity_survives,
   @_root_.Woland.PlanarTree.TypedTree.right_identity_tree,
   @_root_.Woland.PlanarTree.TypedTree.left_identity_tree⟩

-- OWE-4570
theorem identity_survives :
    (type_of% @_root_.Woland.SymmetricGateQuotient.identity_survives) :=
  @_root_.Woland.SymmetricGateQuotient.identity_survives

end Reasoning.GradeOne.TreeOperations
