-- Censusing the original propositions alone distinguishes signature dependencies from proof tactics.
import Reasoning.GradeOne.OriginalRationalGates
def signature_guardrail_rejects_before_primary : Prop := type_of% @_root_.guardrail_rejects_before_primary
#print axioms signature_guardrail_rejects_before_primary
def signature_primary_decrease_accepts : Prop := type_of% @_root_.primary_decrease_accepts
#print axioms signature_primary_decrease_accepts
def signature_primary_increase_rejects : Prop := type_of% @_root_.primary_increase_rejects
#print axioms signature_primary_increase_rejects
def signature_secondary_increase_rejects : Prop := type_of% @_root_.secondary_increase_rejects
#print axioms signature_secondary_increase_rejects
def signature_collapsed_pair_passes : Prop := type_of% @_root_.collapsed_pair_passes
#print axioms signature_collapsed_pair_passes
def signature_deletion_shaped_passes : Prop := type_of% @_root_.deletion_shaped_passes
#print axioms signature_deletion_shaped_passes
def signature_lift_accepts : Prop := type_of% @_root_.lift_accepts
#print axioms signature_lift_accepts
def signature_lift_rejects : Prop := type_of% @_root_.lift_rejects
#print axioms signature_lift_rejects
def signature_lower_xi_in_score_tie : Prop := type_of% @_root_.lower_xi_in_score_tie
#print axioms signature_lower_xi_in_score_tie
def signature_name_orders_exact_tie : Prop := type_of% @_root_.name_orders_exact_tie
#print axioms signature_name_orders_exact_tie
def signature_outside_eps_loses : Prop := type_of% @_root_.outside_eps_loses
#print axioms signature_outside_eps_loses
def signature_ratio_infinite_rejects : Prop := type_of% @_root_.ratio_infinite_rejects
#print axioms signature_ratio_infinite_rejects
def signature_ratio_positive_admits : Prop := type_of% @_root_.ratio_positive_admits
#print axioms signature_ratio_positive_admits
def signature_ratio_positive_rejects : Prop := type_of% @_root_.ratio_positive_rejects
#print axioms signature_ratio_positive_rejects
def signature_tearing_after_descent : Prop := type_of% @_root_.tearing_after_descent
#print axioms signature_tearing_after_descent
