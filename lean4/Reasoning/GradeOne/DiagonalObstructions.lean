import Level20AutopoieticCohomology

namespace Reasoning.GradeOne.DiagonalObstructions

-- OWE-4680
theorem boolean_diagonal_obstruction :
    (type_of% @_root_.MSSN.Level20.boolean_diagonal_obstruction) :=
  @_root_.MSSN.Level20.boolean_diagonal_obstruction

-- OWE-4681
theorem godel_break_mandatory_on_self_reflection :
    (type_of% @_root_.MSSN.Level20.godel_break_mandatory_on_self_reflection) :=
  @_root_.MSSN.Level20.godel_break_mandatory_on_self_reflection

-- OWE-4682
theorem grounded_evaluation_disjoint_from_godel_break_laws :
    (type_of% @_root_.MSSN.Level20.grounded_evaluation_disjoint_from_godel_break) ∧
    (type_of% @_root_.MSSN.Level20.boolean_diagonal_obstruction) :=
  ⟨@_root_.MSSN.Level20.grounded_evaluation_disjoint_from_godel_break,
   @_root_.MSSN.Level20.boolean_diagonal_obstruction⟩

end Reasoning.GradeOne.DiagonalObstructions
