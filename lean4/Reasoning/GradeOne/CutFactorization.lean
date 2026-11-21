import core_l025_30_diagonal_shortcut_refusal

namespace Reasoning.GradeOne.CutFactorization

-- OWE-4292
theorem clean_boundary_factorization_requires_declared_cut :
    (type_of% @_root_.PaperAE006.clean_boundary_factorization_requires_declared_cut) :=
  @_root_.PaperAE006.clean_boundary_factorization_requires_declared_cut

-- OWE-4293
theorem diagonal_shortcut_refuses_clean_boundary_factorization_laws :
    (type_of% @_root_.PaperAE006.diagonal_shortcut_refuses_clean_boundary_factorization) ∧
    (type_of% @_root_.PaperAE006.undeclared_diagonal_trace_refuses_clean_factorization) :=
  ⟨@_root_.PaperAE006.diagonal_shortcut_refuses_clean_boundary_factorization,
   @_root_.PaperAE006.undeclared_diagonal_trace_refuses_clean_factorization⟩

-- OWE-4294
theorem missing_factorization_data_blocks_clean_boundary_laws :
    (type_of% @_root_.PaperAE006.missing_factorization_data_blocks_clean_boundary) ∧
    (type_of% @_root_.PaperAE006.missing_factorization_data_refuses_clean_boundary) :=
  ⟨@_root_.PaperAE006.missing_factorization_data_blocks_clean_boundary,
   @_root_.PaperAE006.missing_factorization_data_refuses_clean_boundary⟩

end Reasoning.GradeOne.CutFactorization
