import TotalUnimodularity

namespace Reasoning.GradeOne.Incidence

-- OWE-4674
theorem columnSum_bounded :
    (type_of% @_root_.SymbolGame.columnSum_bounded) :=
  @_root_.SymbolGame.columnSum_bounded

-- OWE-4675
theorem incidenceEntry_target_laws :
    (type_of% @_root_.SymbolGame.incidenceEntry_target) ∧
    (type_of% @_root_.SymbolGame.incidenceEntry_source) ∧
    (type_of% @_root_.SymbolGame.incidenceEntry_other) :=
  ⟨@_root_.SymbolGame.incidenceEntry_target,
   @_root_.SymbolGame.incidenceEntry_source,
   @_root_.SymbolGame.incidenceEntry_other⟩

-- OWE-4676
theorem zero_defect_iff_exact :
    (type_of% @_root_.SymbolGame.zero_defect_iff_exact) :=
  @_root_.SymbolGame.zero_defect_iff_exact

end Reasoning.GradeOne.Incidence
