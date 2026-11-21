import Family
import FidelityAdequacy
import GrammarDepthCeiling

namespace Reasoning.GradeOne.Grammar

-- OWE-4355
theorem expressivity_norm_le_grammar_ceiling_laws :
    (type_of% @_root_.OmegaCosmology.SymbolGame.expressivity_norm_le_grammar_ceiling) ∧
    (type_of% @_root_.OmegaCosmology.SymbolGame.grammarCeiling_zero) ∧
    (type_of% @_root_.OmegaCosmology.SymbolGame.grammarCeiling_one) ∧
    (type_of% @_root_.OmegaCosmology.SymbolGame.grammarCeiling_two) ∧
    (type_of% @_root_.OmegaCosmology.SymbolGame.grammarCeiling_three) ∧
    (type_of% @_root_.OmegaCosmology.SymbolGame.grammarCeiling_four) ∧
    (type_of% @_root_.OmegaCosmology.SymbolGame.grammarCeiling_eight) ∧
    (type_of% @_root_.OmegaCosmology.SymbolGame.expressivityNorm_le_length_mul_cap) :=
  ⟨@_root_.OmegaCosmology.SymbolGame.expressivity_norm_le_grammar_ceiling,
   @_root_.OmegaCosmology.SymbolGame.grammarCeiling_zero,
   @_root_.OmegaCosmology.SymbolGame.grammarCeiling_one,
   @_root_.OmegaCosmology.SymbolGame.grammarCeiling_two,
   @_root_.OmegaCosmology.SymbolGame.grammarCeiling_three,
   @_root_.OmegaCosmology.SymbolGame.grammarCeiling_four,
   @_root_.OmegaCosmology.SymbolGame.grammarCeiling_eight,
   @_root_.OmegaCosmology.SymbolGame.expressivityNorm_le_length_mul_cap⟩

-- OWE-4356
theorem expressivityNorm_le_length_mul_cap :
    (type_of% @_root_.OmegaCosmology.SymbolGame.expressivityNorm_le_length_mul_cap) :=
  @_root_.OmegaCosmology.SymbolGame.expressivityNorm_le_length_mul_cap

-- OWE-4357
theorem replay_fidelity_clause_iff_laws :
    (type_of% @_root_.PaperER007.replay_fidelity_clause_iff) ∧
    (type_of% @_root_.PaperER007.replay_all_eight_fidelity_iff) :=
  ⟨@_root_.PaperER007.replay_fidelity_clause_iff,
   @_root_.PaperER007.replay_all_eight_fidelity_iff⟩

-- OWE-4360
theorem fixed_alphabet_nesting_preserves_declarations_laws :
    (type_of% @_root_.PaperER007.FixedAlphabetTerm.fixed_alphabet_nesting_preserves_declarations) ∧
    (type_of% @_root_.PaperER007.FixedAlphabetTerm.fixed_alphabet_nesting_introduces_no_undeclared_operators) :=
  ⟨@_root_.PaperER007.FixedAlphabetTerm.fixed_alphabet_nesting_preserves_declarations,
   @_root_.PaperER007.FixedAlphabetTerm.fixed_alphabet_nesting_introduces_no_undeclared_operators⟩

end Reasoning.GradeOne.Grammar
