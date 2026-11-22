import Reasoning.GradeOne.RationalGates.Agreement

/-! Transport the entire quantified proposition for each assigned declaration. -/

namespace Reasoning.GradeOne.RationalGates

theorem guardrail_rejects_before_primary_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.guardrail_rejects_before_primary) ↔
    (type_of% @_root_.guardrail_rejects_before_primary) := by
  simp only [admits_agrees, ← q_sub, ← lt_q]

theorem primary_decrease_accepts_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.primary_decrease_accepts) ↔
    (type_of% @_root_.primary_decrease_accepts) := by
  simp only [admits_agrees, ← q_sub, ← lt_q]

theorem primary_increase_rejects_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.primary_increase_rejects) ↔
    (type_of% @_root_.primary_increase_rejects) := by
  simp only [admits_agrees]

theorem secondary_increase_rejects_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.secondary_increase_rejects) ↔
    (type_of% @_root_.secondary_increase_rejects) := by
  simp only [admits_agrees, ← q_sub, ← le_q]

theorem collapsed_pair_passes_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.collapsed_pair_passes) ↔
    (type_of% @_root_.collapsed_pair_passes) := by
  simp only [ratioAdmits_agrees]

theorem deletion_shaped_passes_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.deletion_shaped_passes) ↔
    (type_of% @_root_.deletion_shaped_passes) := by
  simp only [passesGuards_agrees]

theorem lift_accepts_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.lift_accepts) ↔
    (type_of% @_root_.lift_accepts) := by
  simp only [liftAdmitted_agrees, ← q_half, ← q_mul, ← q_add, ← lt_q]

theorem lift_rejects_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.lift_rejects) ↔
    (type_of% @_root_.lift_rejects) := by
  simp only [liftAdmitted_agrees, ← q_half, ← q_mul, ← q_add, ← le_q]

theorem lower_xi_in_score_tie_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.lower_xi_in_score_tie) ↔
    (type_of% @_root_.lower_xi_in_score_tie) := by
  simp only [select2_agrees, ← q_add, ← lt_q]

theorem name_orders_exact_tie_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.name_orders_exact_tie) ↔
    (type_of% @_root_.name_orders_exact_tie) := by
  simp only [select2_agrees, nameLT_iff]

theorem outside_eps_loses_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.outside_eps_loses) ↔
    (type_of% @_root_.outside_eps_loses) := by
  simp only [select2_agrees, ← q_add, ← lt_q]

theorem ratio_infinite_rejects_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.ratio_infinite_rejects) ↔
    (type_of% @_root_.ratio_infinite_rejects) := by
  simp only [ratioAdmits_agrees]

theorem ratio_positive_admits_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.ratio_positive_admits) ↔
    (type_of% @_root_.ratio_positive_admits) := by
  simp only [ratioAdmits_agrees, ← q_mul, ← le_q]

theorem ratio_positive_rejects_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.ratio_positive_rejects) ↔
    (type_of% @_root_.ratio_positive_rejects) := by
  simp only [ratioAdmits_agrees, ← q_mul, ← lt_q]

theorem tearing_after_descent_iff :
    (type_of% @Reasoning.GradeOne.RationalGates.tearing_after_descent) ↔
    (type_of% @_root_.tearing_after_descent) := by
  simp only [passesGuards_agrees, ratioAdmits_agrees]

end Reasoning.GradeOne.RationalGates
