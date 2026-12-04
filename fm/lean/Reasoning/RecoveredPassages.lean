import Derivation.TransitionTransport
import RefinedSums
import ConcreteHintDPO
import ExplicitGraftLaws
import ExplicitInputAction
import GateIdeal
import SymmetricGateQuotient

/-! Exact theorem types from the read-only recovered sources. The module receipt binds their import closure. -/
namespace Reasoning.RecoveredPassages

/-- OWE-3026. -/
theorem transStep_rename_fwd : type_of% @Derivation.transStep_rename_fwd := @Derivation.transStep_rename_fwd
theorem transStep_image_total : type_of% @Derivation.transStep_image_total := @Derivation.transStep_image_total

/-- OWE-3027. -/
theorem pos_every_depth : type_of% @RefinedSums.pos_every_depth := @RefinedSums.pos_every_depth
theorem pos_sums_exact : type_of% @RefinedSums.pos_sums_exact := @RefinedSums.pos_sums_exact
theorem pos_nodes : type_of% @RefinedSums.pos_nodes := @RefinedSums.pos_nodes
theorem near_tight_every_depth : type_of% @RefinedSums.near_tight_every_depth := @RefinedSums.near_tight_every_depth
theorem near_far_every_depth : type_of% @RefinedSums.near_far_every_depth := @RefinedSums.near_far_every_depth

def sumSquares : Nat → Int
  | 0 => 0
  | n + 1 => sumSquares n + (n : Int)^2

theorem squares_scaled (n : Nat) :
    6 * sumSquares n = (n : Int) * (n - 1 : Int) * (2 * n - 1 : Int) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [sumSquares, Int.natCast_succ]
    rw [Int.mul_add, ih]
    simp only [Int.add_sub_cancel, Int.pow_succ, Int.pow_zero, Int.one_mul,
      Int.two_mul, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
      Int.mul_one, Int.one_mul, Int.mul_assoc]
    simp only [Int.mul_comm _ 2, Int.two_mul, Int.mul_add]
    omega

/-- OWE-3028. -/
theorem hint_pushout : type_of% @Woland.ConcreteHintDPO.hint_pushout := @Woland.ConcreteHintDPO.hint_pushout
theorem mediator_host : type_of% @Woland.ConcreteHintDPO.mediator_host := @Woland.ConcreteHintDPO.mediator_host
theorem mediator_rule : type_of% @Woland.ConcreteHintDPO.mediator_rule := @Woland.ConcreteHintDPO.mediator_rule
theorem mediator_unique : type_of% @Woland.ConcreteHintDPO.mediator_unique := @Woland.ConcreteHintDPO.mediator_unique

/-- OWE-3029. -/
theorem selected_hint_dpo : type_of% @Woland.ConcreteHintDPO.selected_hint_dpo := @Woland.ConcreteHintDPO.selected_hint_dpo
theorem selected_square_commutes : type_of% @Woland.ConcreteHintDPO.selected_square_commutes := @Woland.ConcreteHintDPO.selected_square_commutes

/-- OWE-3030. -/
theorem graft_disjoint : type_of% @Woland.InputAction.ExplicitTree.graft_disjoint := @Woland.InputAction.ExplicitTree.graft_disjoint
theorem graft_disjoint_ordered : type_of% @Woland.InputAction.ExplicitTree.graft_disjoint_ordered := @Woland.InputAction.ExplicitTree.graft_disjoint_ordered

/-- OWE-3031. -/
theorem graft_left_unit : type_of% @Woland.InputAction.ExplicitTree.graft_left_unit := @Woland.InputAction.ExplicitTree.graft_left_unit
theorem graft_right_unit : type_of% @Woland.InputAction.ExplicitTree.graft_right_unit := @Woland.InputAction.ExplicitTree.graft_right_unit

/-- OWE-3032. -/
theorem graft_nested : type_of% @Woland.InputAction.ExplicitTree.graft_nested := @Woland.InputAction.ExplicitTree.graft_nested

/-- OWE-3033. -/
theorem splice_disjoint : type_of% @Woland.InputAction.splice_disjoint := @Woland.InputAction.splice_disjoint

/-- OWE-3034. -/
theorem splice_nested : type_of% @Woland.InputAction.splice_nested := @Woland.InputAction.splice_nested
theorem nested_coordinate : type_of% @Woland.InputAction.nested_coordinate := @Woland.InputAction.nested_coordinate
theorem nestedLeft_natural : type_of% @Woland.InputAction.nestedLeft_natural := @Woland.InputAction.nestedLeft_natural
theorem nestedRight_natural : type_of% @Woland.InputAction.nestedRight_natural := @Woland.InputAction.nestedRight_natural
theorem nestedLeft_surjective : type_of% @Woland.InputAction.nestedLeft_surjective := @Woland.InputAction.nestedLeft_surjective

/-- OWE-3035. -/
theorem graft_outer_action : type_of% @Woland.InputAction.ExplicitTree.graft_outer_action := @Woland.InputAction.ExplicitTree.graft_outer_action
theorem graft_inner_action : type_of% @Woland.InputAction.ExplicitTree.graft_inner_action := @Woland.InputAction.ExplicitTree.graft_inner_action

/-- OWE-3036. -/
theorem project_eq_bottom_iff : type_of% @Woland.GateIdeal.project_eq_bottom_iff := @Woland.GateIdeal.project_eq_bottom_iff
theorem project_eq_project_iff : type_of% @Woland.GateIdeal.project_eq_project_iff := @Woland.GateIdeal.project_eq_project_iff

/-- OWE-3037. -/
theorem project_substitution : type_of% @Woland.GateIdeal.project_substitution := @Woland.GateIdeal.project_substitution
theorem bottom_outer_absorbs : type_of% @Woland.GateIdeal.bottom_outer_absorbs := @Woland.GateIdeal.bottom_outer_absorbs
theorem bottom_inner_absorbs : type_of% @Woland.GateIdeal.bottom_inner_absorbs := @Woland.GateIdeal.bottom_inner_absorbs

/-- OWE-3038. -/
theorem action_respects_rees : type_of% @Woland.SymmetricGateQuotient.action_respects_rees := @Woland.SymmetricGateQuotient.action_respects_rees
theorem quotientAction_identity : type_of% @Woland.SymmetricGateQuotient.quotientAction_identity := @Woland.SymmetricGateQuotient.quotientAction_identity
theorem quotientAction_comp : type_of% @Woland.SymmetricGateQuotient.quotientAction_comp := @Woland.SymmetricGateQuotient.quotientAction_comp
theorem quotientAction_inverse : type_of% @Woland.SymmetricGateQuotient.quotientAction_inverse := @Woland.SymmetricGateQuotient.quotientAction_inverse

/-- OWE-3039. -/
theorem compose_action : type_of% @Woland.SymmetricGateQuotient.TypedExternal.compose_action := @Woland.SymmetricGateQuotient.TypedExternal.compose_action
theorem quotientSubstitute_action : type_of% @Woland.SymmetricGateQuotient.quotientSubstitute_action := @Woland.SymmetricGateQuotient.quotientSubstitute_action

/-- OWE-3040. -/
theorem quotient_left_unit : type_of% @Woland.SymmetricGateQuotient.quotient_left_unit := @Woland.SymmetricGateQuotient.quotient_left_unit
theorem quotient_right_unit : type_of% @Woland.SymmetricGateQuotient.quotient_right_unit := @Woland.SymmetricGateQuotient.quotient_right_unit

/-- OWE-3041. -/
theorem quotient_nested : type_of% @Woland.SymmetricGateQuotient.quotient_nested := @Woland.SymmetricGateQuotient.quotient_nested
theorem quotient_disjoint : type_of% @Woland.SymmetricGateQuotient.quotient_disjoint := @Woland.SymmetricGateQuotient.quotient_disjoint

end Reasoning.RecoveredPassages
