import l1c_lp_cochains
import l1c_lp_strict_uniqueness
import l1c_t01_attainment
import l1c_t02_quotient_norm
import l1c_t04_complementary_slackness

namespace Reasoning.GradeOne.FiniteCochainNorms

-- OWE-4605
theorem lp_defect_nonneg :
    (type_of% @_root_.lp_defect_nonneg) :=
  @_root_.lp_defect_nonneg

-- OWE-4606
theorem lp_pow_norm_nonneg :
    (type_of% @_root_.lp_pow_norm_nonneg) :=
  @_root_.lp_pow_norm_nonneg

-- OWE-4607
theorem phi_p_3_nonneg :
    (type_of% @_root_.phi_p_3_nonneg) :=
  @_root_.phi_p_3_nonneg

-- OWE-4609
theorem l2sq3_zero_iff :
    (type_of% @_root_.l2sq3_zero_iff) :=
  @_root_.l2sq3_zero_iff

-- OWE-4611
theorem potential_v1_le_edge0 :
    (type_of% @_root_.potential_v1_le_edge0) :=
  @_root_.potential_v1_le_edge0

-- OWE-4612
theorem potential_v2_le_edge_sum :
    (type_of% @_root_.potential_v2_le_edge_sum) :=
  @_root_.potential_v2_le_edge_sum

-- OWE-4613
theorem cycle3_d0_add :
    (type_of% @_root_.cycle3_d0_add) :=
  @_root_.cycle3_d0_add

-- OWE-4614
theorem l1_norm3_positive_definite :
    (type_of% @_root_.l1_norm3_positive_definite) :=
  @_root_.l1_norm3_positive_definite

-- OWE-4615
theorem residual3_add :
    (type_of% @_root_.residual3_add) :=
  @_root_.residual3_add

-- OWE-4616
theorem l1_norm3_eq_cast_laws :
    (type_of% @_root_.l1_norm3_eq_cast) ∧
    (type_of% @_root_.l1_norm3_nat_triangle) :=
  ⟨@_root_.l1_norm3_eq_cast,
   @_root_.l1_norm3_nat_triangle⟩

-- OWE-4617
theorem pairing_eq_l1_norm_of_cs :
    (type_of% @_root_.pairing_eq_l1_norm_of_cs) :=
  @_root_.pairing_eq_l1_norm_of_cs

end Reasoning.GradeOne.FiniteCochainNorms
