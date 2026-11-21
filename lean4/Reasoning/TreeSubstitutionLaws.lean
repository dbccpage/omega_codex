import ConcretePromptRewrite
import ExplicitGraftLaws
import ExplicitInputAction
import GateIdeal
import PlanarTree
import ProtectedRewrite
import SlotSelection
import SymmetricGateQuotient

namespace Reasoning.TreeSubstitutionLaws

-- OWE-3392

theorem step_preserves_source : type_of% @Woland.ConcretePromptRewrite.step_preserves_source :=
  @Woland.ConcretePromptRewrite.step_preserves_source

theorem step_preserves_fields : type_of% @Woland.ConcretePromptRewrite.step_preserves_fields :=
  @Woland.ConcretePromptRewrite.step_preserves_fields

theorem step_preserves_observations : type_of% @Woland.ConcretePromptRewrite.step_preserves_observations :=
  @Woland.ConcretePromptRewrite.step_preserves_observations

theorem step_exact_graph_delta : type_of% @Woland.ConcretePromptRewrite.step_exact_graph_delta :=
  @Woland.ConcretePromptRewrite.step_exact_graph_delta

-- OWE-3393

theorem splice_left_unit : type_of% @Woland.InputAction.splice_left_unit :=
  @Woland.InputAction.splice_left_unit

theorem splice_right_unit : type_of% @Woland.InputAction.splice_right_unit :=
  @Woland.InputAction.splice_right_unit

-- OWE-3394

theorem tree_fork : type_of% @Woland.InputAction.tree_fork :=
  @Woland.InputAction.tree_fork

theorem forest_fork : type_of% @Woland.InputAction.forest_fork :=
  @Woland.InputAction.forest_fork

-- OWE-3395

theorem act_tree : type_of% @Woland.InputAction.ExplicitTree.act_tree :=
  @Woland.InputAction.ExplicitTree.act_tree

theorem act_identity : type_of% @Woland.InputAction.ExplicitTree.act_identity :=
  @Woland.InputAction.ExplicitTree.act_identity

theorem act_composition : type_of% @Woland.InputAction.ExplicitTree.act_composition :=
  @Woland.InputAction.ExplicitTree.act_composition

theorem act_inverse : type_of% @Woland.InputAction.ExplicitTree.act_inverse :=
  @Woland.InputAction.ExplicitTree.act_inverse

theorem action_boundary : type_of% @Woland.InputAction.ExplicitTree.action_boundary :=
  @Woland.InputAction.ExplicitTree.action_boundary

-- OWE-3396

theorem flatten_unflatten : type_of% @Woland.InputAction.flatten_unflatten :=
  @Woland.InputAction.flatten_unflatten

theorem unflatten_flatten : type_of% @Woland.InputAction.unflatten_flatten :=
  @Woland.InputAction.unflatten_flatten

-- OWE-3397

theorem graft_wellTyped : type_of% @Woland.InputAction.ExplicitTree.graft_wellTyped :=
  @Woland.InputAction.ExplicitTree.graft_wellTyped

theorem graft_boundary : type_of% @Woland.InputAction.ExplicitTree.graft_boundary :=
  @Woland.InputAction.ExplicitTree.graft_boundary

theorem graft_output : type_of% @Woland.InputAction.ExplicitTree.graft_output :=
  @Woland.InputAction.ExplicitTree.graft_output

-- OWE-3398

theorem splice_refl : type_of% @Woland.InputAction.splice_refl :=
  @Woland.InputAction.splice_refl

theorem splice_comp : type_of% @Woland.InputAction.splice_comp :=
  @Woland.InputAction.splice_comp

theorem splice_outer_action : type_of% @Woland.InputAction.splice_outer_action :=
  @Woland.InputAction.splice_outer_action

theorem splice_inner_action : type_of% @Woland.InputAction.splice_inner_action :=
  @Woland.InputAction.splice_inner_action

-- OWE-3399

theorem seed_is_generated : type_of% @Woland.GateIdeal.Generated.failed :=
  @Woland.GateIdeal.Generated.failed

theorem generated_minimal : type_of% @Woland.GateIdeal.generated_minimal :=
  @Woland.GateIdeal.generated_minimal

-- OWE-3400

theorem generated_occurrence_nonempty : type_of% @Woland.GateIdeal.generated_occurrence_nonempty :=
  @Woland.GateIdeal.generated_occurrence_nonempty

theorem generated_occurrence_proper : type_of% @Woland.GateIdeal.generated_occurrence_proper :=
  @Woland.GateIdeal.generated_occurrence_proper

theorem generated_occurrence_retains_failure : type_of% @Woland.GateIdeal.generated_occurrence_retains_failure :=
  @Woland.GateIdeal.generated_occurrence_retains_failure

theorem failed_child_cannot_be_erased : type_of% @Woland.GateIdeal.failed_child_cannot_be_erased :=
  @Woland.GateIdeal.failed_child_cannot_be_erased

-- OWE-3401

theorem output_failure_not_postcomposition_closed : type_of% @Woland.GateIdeal.output_failure_not_postcomposition_closed :=
  @Woland.GateIdeal.output_failure_not_postcomposition_closed

-- OWE-3402

theorem rees_refl : type_of% @Woland.GateIdeal.rees_refl :=
  @Woland.GateIdeal.rees_refl

theorem rees_symm : type_of% @Woland.GateIdeal.rees_symm :=
  @Woland.GateIdeal.rees_symm

theorem rees_trans : type_of% @Woland.GateIdeal.rees_trans :=
  @Woland.GateIdeal.rees_trans

theorem rees_substitution_congr : type_of% @Woland.GateIdeal.rees_substitution_congr :=
  @Woland.GateIdeal.rees_substitution_congr

-- OWE-3405

theorem compose_assoc : type_of% @Woland.PlanarTree.Context.compose_assoc :=
  @Woland.PlanarTree.Context.compose_assoc

theorem compose_left_identity : type_of% @Woland.PlanarTree.Context.compose_left_identity :=
  @Woland.PlanarTree.Context.compose_left_identity

theorem compose_right_identity : type_of% @Woland.PlanarTree.Context.compose_right_identity :=
  @Woland.PlanarTree.Context.compose_right_identity

theorem fill_compose : type_of% @Woland.PlanarTree.Context.fill_compose :=
  @Woland.PlanarTree.Context.fill_compose

theorem compose_index : type_of% @Woland.PlanarTree.Context.compose_index :=
  @Woland.PlanarTree.Context.compose_index

-- OWE-3406

theorem fill_inputs : type_of% @Woland.PlanarTree.Context.fill_inputs :=
  @Woland.PlanarTree.Context.fill_inputs

theorem fill_wellTyped : type_of% @Woland.PlanarTree.Context.fill_wellTyped :=
  @Woland.PlanarTree.Context.fill_wellTyped

theorem typed_substitution : type_of% @Woland.PlanarTree.Context.typed_substitution :=
  @Woland.PlanarTree.Context.typed_substitution

-- OWE-3407

theorem disjoint_substitution : type_of% @Woland.PlanarTree.Fork.disjoint_substitution :=
  @Woland.PlanarTree.Fork.disjoint_substitution

theorem right_index_reindexed : type_of% @Woland.PlanarTree.Fork.right_index_reindexed :=
  @Woland.PlanarTree.Fork.right_index_reindexed

theorem left_precedes_right : type_of% @Woland.PlanarTree.Fork.left_precedes_right :=
  @Woland.PlanarTree.Fork.left_precedes_right

-- OWE-3408

theorem branch_terminating : type_of% @Woland.ProtectedRewrite.branch_terminating :=
  @Woland.ProtectedRewrite.branch_terminating

theorem branch_to_b : type_of% @Woland.ProtectedRewrite.branch_to_b :=
  @Woland.ProtectedRewrite.branch_to_b

theorem branch_to_c : type_of% @Woland.ProtectedRewrite.branch_to_c :=
  @Woland.ProtectedRewrite.branch_to_c

theorem branch_b_normal : type_of% @Woland.ProtectedRewrite.branch_b_normal :=
  @Woland.ProtectedRewrite.branch_b_normal

theorem branch_c_normal : type_of% @Woland.ProtectedRewrite.branch_c_normal :=
  @Woland.ProtectedRewrite.branch_c_normal

theorem branch_not_confluent : type_of% @Woland.ProtectedRewrite.branch_not_confluent :=
  @Woland.ProtectedRewrite.branch_not_confluent

theorem branch_not_locally_confluent : type_of% @Woland.ProtectedRewrite.branch_not_locally_confluent :=
  @Woland.ProtectedRewrite.branch_not_locally_confluent

theorem admittedStep_preserves_boundary : type_of% @Woland.ProtectedRewrite.admittedStep_preserves_boundary :=
  @Woland.ProtectedRewrite.admittedStep_preserves_boundary

-- OWE-3409

theorem reachable_normal_forms_unique : type_of% @Woland.ProtectedRewrite.reachable_normal_forms_unique :=
  @Woland.ProtectedRewrite.reachable_normal_forms_unique

theorem admitted_normal_forms_unique_with_boundary : type_of% @Woland.ProtectedRewrite.admitted_normal_forms_unique_with_boundary :=
  @Woland.ProtectedRewrite.admitted_normal_forms_unique_with_boundary

-- OWE-3410

theorem unique_at_index : type_of% @Woland.PlanarTree.Context.unique_at_index :=
  @Woland.PlanarTree.Context.unique_at_index

theorem select_unique_complete : type_of% @Woland.PlanarTree.Tree.select_unique_complete :=
  @Woland.PlanarTree.Tree.select_unique_complete

-- OWE-3411

theorem select_correct : type_of% @Woland.PlanarTree.Tree.select_correct :=
  @Woland.PlanarTree.Tree.select_correct

theorem select_complete : type_of% @Woland.PlanarTree.Tree.select_complete :=
  @Woland.PlanarTree.Tree.select_complete

theorem select_none_iff : type_of% @Woland.PlanarTree.Tree.select_none_iff :=
  @Woland.PlanarTree.Tree.select_none_iff

-- OWE-3412

theorem compositionContext_correct : type_of% @Woland.PlanarTree.TypedTree.compositionContext_correct :=
  @Woland.PlanarTree.TypedTree.compositionContext_correct

open Woland Woland.PlanarTree in
theorem compose_by_selected_fill {Colour : Type u} {Label : Type v} (signature : Label → GateIdeal.Profile Colour)
    {outer inner : GateIdeal.Profile Colour} (slot : GateIdeal.Slot outer inner)
    (f : TypedTree signature outer) (g : TypedTree signature inner) :
    (TypedTree.compose signature slot f g).tree = (TypedTree.compositionContext signature slot f).fill g.tree := rfl

open Woland Woland.PlanarTree in
theorem bound_label_ideal {Colour : Type u} {Label : Type v} (signature : Label → GateIdeal.Profile Colour)
    (bad : Label → Prop) {p : GateIdeal.Profile Colour} (f : TypedTree signature p) :
    (typedTreeIdeal signature bad).rejected f ↔ f.tree.Rejected bad := Iff.rfl

-- OWE-3413

theorem typed_quotient_substitution : type_of% @Woland.PlanarTree.typed_quotient_substitution :=
  @Woland.PlanarTree.typed_quotient_substitution

-- OWE-3414

theorem comp_assoc : type_of% @Woland.SymmetricGateQuotient.ProfileAction.comp_assoc :=
  @Woland.SymmetricGateQuotient.ProfileAction.comp_assoc

theorem comp_identity : type_of% @Woland.SymmetricGateQuotient.ProfileAction.comp_identity :=
  @Woland.SymmetricGateQuotient.ProfileAction.comp_identity

theorem identity_comp : type_of% @Woland.SymmetricGateQuotient.ProfileAction.identity_comp :=
  @Woland.SymmetricGateQuotient.ProfileAction.identity_comp

theorem comp_inverse : type_of% @Woland.SymmetricGateQuotient.ProfileAction.comp_inverse :=
  @Woland.SymmetricGateQuotient.ProfileAction.comp_inverse

theorem inverse_comp : type_of% @Woland.SymmetricGateQuotient.ProfileAction.inverse_comp :=
  @Woland.SymmetricGateQuotient.ProfileAction.inverse_comp

theorem external_act_identity : type_of% @Woland.SymmetricGateQuotient.TypedExternal.act_identity :=
  @Woland.SymmetricGateQuotient.TypedExternal.act_identity

theorem external_act_comp : type_of% @Woland.SymmetricGateQuotient.TypedExternal.act_comp :=
  @Woland.SymmetricGateQuotient.TypedExternal.act_comp

theorem external_act_inverse : type_of% @Woland.SymmetricGateQuotient.TypedExternal.act_inverse :=
  @Woland.SymmetricGateQuotient.TypedExternal.act_inverse

theorem external_act_rejected_iff : type_of% @Woland.SymmetricGateQuotient.TypedExternal.act_rejected_iff :=
  @Woland.SymmetricGateQuotient.TypedExternal.act_rejected_iff

-- OWE-3415

theorem graft_rejected_iff : type_of% @Woland.SymmetricGateQuotient.graft_rejected_iff :=
  @Woland.SymmetricGateQuotient.graft_rejected_iff

theorem compose_rejected_iff : type_of% @Woland.SymmetricGateQuotient.TypedExternal.compose_rejected_iff :=
  @Woland.SymmetricGateQuotient.TypedExternal.compose_rejected_iff

theorem any_gate_projects_to_bottom : type_of% @Woland.SymmetricGateQuotient.any_gate_projects_to_bottom :=
  @Woland.SymmetricGateQuotient.any_gate_projects_to_bottom

end Reasoning.TreeSubstitutionLaws
