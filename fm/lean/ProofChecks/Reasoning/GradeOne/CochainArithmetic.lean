import Aleph.«0.4.1.0.0.IntegerCochains»
import Aleph.«0.4.1.0.1.ObjectiveGap»

namespace Reasoning.GradeOne.CochainArithmetic

-- OWE-4362
theorem coboundary_nilpotent :
    (type_of% @_root_.MSSN.Level17.coboundary_nilpotent) :=
  @_root_.MSSN.Level17.coboundary_nilpotent

-- OWE-4364
theorem rat_scale_monotonic_laws :
    (type_of% @_root_.MSSN.Level18.rat_scale_monotonic) ∧
    (type_of% @_root_.MSSN.Level18.rat_unscale_monotonic) ∧
    (type_of% @_root_.MSSN.Level18.exact_rat_div_sound) :=
  ⟨@_root_.MSSN.Level18.rat_scale_monotonic,
   @_root_.MSSN.Level18.rat_unscale_monotonic,
   @_root_.MSSN.Level18.exact_rat_div_sound⟩

-- OWE-4365
theorem lp_weak_duality_gap_nonnegative_laws :
    (type_of% @_root_.MSSN.Level18.lp_weak_duality_gap_nonnegative) ∧
    (type_of% @_root_.MSSN.Level18.lp_zero_duality_gap_optimality) ∧
    (type_of% @_root_.MSSN.Level18.lp_defect_forces_positive_gap) :=
  ⟨@_root_.MSSN.Level18.lp_weak_duality_gap_nonnegative,
   @_root_.MSSN.Level18.lp_zero_duality_gap_optimality,
   @_root_.MSSN.Level18.lp_defect_forces_positive_gap⟩

end Reasoning.GradeOne.CochainArithmetic
