import Reasoning.AgentFour.EmptyContexts
import Reasoning.AgentFour.FactorsAndCosts
import Reasoning.AgentFour.FiniteReaders
import Reasoning.AgentFour.MatrixWitnesses
import Reasoning.AgentFour.ReportCalculus

namespace Reasoning.AgentFour.Aliases

-- OWE-4977
theorem coarsening : type_of% @Reasoning.AgentFour.FactorsAndCosts.coarsening :=
  @Reasoning.AgentFour.FactorsAndCosts.coarsening

-- OWE-4978
theorem image_composition : type_of% @Reasoning.AgentFour.FactorsAndCosts.image_composition :=
  @Reasoning.AgentFour.FactorsAndCosts.image_composition

-- OWE-4984
theorem reconstruction_comparison : type_of% @Reasoning.AgentFour.FactorsAndCosts.reconstruction_comparison :=
  @Reasoning.AgentFour.FactorsAndCosts.reconstruction_comparison

-- OWE-4986
theorem swap_names : type_of% @Reasoning.AgentFour.FactorsAndCosts.swap_names :=
  @Reasoning.AgentFour.FactorsAndCosts.swap_names

-- OWE-4988
theorem structural_unit : type_of% @Reasoning.AgentFour.FactorsAndCosts.structural_unit :=
  @Reasoning.AgentFour.FactorsAndCosts.structural_unit

-- OWE-6004
theorem constant_evaluator : type_of% @Reasoning.AgentFour.FactorsAndCosts.constant_evaluator :=
  @Reasoning.AgentFour.FactorsAndCosts.constant_evaluator

-- OWE-6001
theorem runner_up : type_of% @Reasoning.AgentFour.ReportCalculus.runner_up :=
  @Reasoning.AgentFour.ReportCalculus.runner_up

-- OWE-6016
theorem evidence_inhabited : type_of% @Reasoning.AgentFour.ReportCalculus.evidence_inhabited :=
  @Reasoning.AgentFour.ReportCalculus.evidence_inhabited

-- OWE-6031
theorem parity_obstructions : type_of% @Reasoning.AgentFour.ReportCalculus.parity_obstructions :=
  @Reasoning.AgentFour.ReportCalculus.parity_obstructions

-- OWE-6043
theorem lex_active : type_of% @Reasoning.AgentFour.ReportCalculus.lex_active :=
  @Reasoning.AgentFour.ReportCalculus.lex_active

-- OWE-6094
theorem prefix_order : type_of% @Reasoning.AgentFour.ReportCalculus.prefix_order :=
  @Reasoning.AgentFour.ReportCalculus.prefix_order

-- OWE-6103
theorem supplied_preimage : type_of% @Reasoning.AgentFour.ReportCalculus.supplied_preimage :=
  @Reasoning.AgentFour.ReportCalculus.supplied_preimage

-- OWE-6042
theorem closing_bond : type_of% @Reasoning.AgentFour.FiniteReaders.closing_bond :=
  @Reasoning.AgentFour.FiniteReaders.closing_bond

-- OWE-6227
theorem parity_blocks : type_of% @Reasoning.AgentFour.FiniteReaders.parity_blocks :=
  @Reasoning.AgentFour.FiniteReaders.parity_blocks

-- OWE-6238
theorem twist_depths : type_of% @Reasoning.AgentFour.FiniteReaders.twist_depths :=
  @Reasoning.AgentFour.FiniteReaders.twist_depths

-- OWE-6295
theorem constant_controls : type_of% @Reasoning.AgentFour.FiniteReaders.constant_controls :=
  @Reasoning.AgentFour.FiniteReaders.constant_controls

-- OWE-6325
theorem direct_beq : type_of% @Reasoning.AgentFour.FiniteReaders.direct_beq :=
  @Reasoning.AgentFour.FiniteReaders.direct_beq
theorem beq_dependency_comparison : type_of% @Reasoning.AgentFour.FiniteReaders.beq_dependency_comparison :=
  @Reasoning.AgentFour.FiniteReaders.beq_dependency_comparison

-- OWE-6326
def decideFlag (P : Prop) (d : Decidable (FiniteReaders.zeroRel P false true)) : Decidable P :=
  match d with
  | isTrue yes => isTrue ((FiniteReaders.flag_decision P).1.mp yes)
  | isFalse no => isFalse (fun p => no ((FiniteReaders.flag_decision P).1.mpr p))

theorem flag_decision (P : Prop) : (FiniteReaders.zeroRel P false true ↔ P) ∧
    Nonempty (Decidable (FiniteReaders.zeroRel P false true) → Decidable P) :=
  ⟨(FiniteReaders.flag_decision P).1,⟨decideFlag P⟩⟩

-- OWE-6316
theorem root_collapse : type_of% @Reasoning.AgentFour.EmptyContexts.root_collapse :=
  @Reasoning.AgentFour.EmptyContexts.root_collapse

-- OWE-6396
theorem covariant_triangle : type_of% @Reasoning.AgentFour.MatrixWitnesses.covariant_triangle :=
  @Reasoning.AgentFour.MatrixWitnesses.covariant_triangle

end Reasoning.AgentFour.Aliases
