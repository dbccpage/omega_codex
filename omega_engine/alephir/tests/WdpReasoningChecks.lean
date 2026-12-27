import AlephIR.WdpReasoning

/-!
EPIC000 A1 — executable controls for `AlephIR.WdpReasoning`.

Run from `fm/lean`:
  lake env lean ../../omega_engine/alephir/tests/WdpReasoningChecks.lean

Every control is a kernel-checked `example ... := by decide` over the
concrete theory below, so a wrong verdict fails this file. The requested
theory and goal are kept fixed during each mutation; only the named
field of the certificate changes.

Theory (atoms 0–3, fact 0, ordered rules [0] → 1 and [0,1] → 2):
* positive proof control: the proof of goal 2 is accepted by both checkers;
* positive countermodel control: the model [true, true, true, false] for
  goal 3 is accepted by both checkers;
* six negative controls (three proof mutations, three model mutations)
  are rejected by both checkers.

AuthorityEffect: None.
-/

open AlephIR.WdpReasoning

namespace WdpReasoningChecks

/-- The fixed requested theory: atoms 0–3, fact 0,
ordered rules [0] → 1 and [0,1] → 2. -/
def theoryEx : WTheory :=
  ⟨["a0", "a1", "a2", "a3"], [0], [⟨[0], 1⟩, ⟨[0, 1], 2⟩]⟩

/-- A different theory, used only as a mutated embedded theory:
same atoms and fact, but the second rule is missing. -/
def theoryChanged : WTheory :=
  ⟨["a0", "a1", "a2", "a3"], [0], [⟨[0], 1⟩]⟩

/-- The valid proof of goal 2: fact 0, fire [0] → 1, fire [0,1] → 2.
Step premise lists are indices into the running known list. -/
def proofEx : WProof :=
  ⟨theoryEx, 2, [⟨0, none, []⟩, ⟨1, some 0, [0]⟩, ⟨2, some 1, [0, 1]⟩]⟩

/-- Proof mutation (a): final premise references swapped. -/
def proofSwapped : WProof :=
  ⟨theoryEx, 2, [⟨0, none, []⟩, ⟨1, some 0, [0]⟩, ⟨2, some 1, [1, 0]⟩]⟩

/-- Proof mutation (b): wrong embedded goal (3 instead of 2). -/
def proofWrongGoal : WProof :=
  ⟨theoryEx, 3, proofEx.steps⟩

/-- Proof mutation (c): changed embedded theory. -/
def proofChangedTheory : WProof :=
  ⟨theoryChanged, 2, proofEx.steps⟩

/-- The valid countermodel for goal 3: values [true, true, true, false]. -/
def modelEx : WModel :=
  ⟨theoryEx, 3, [true, true, true, false]⟩

/-- Model mutation (d): wrong embedded goal (2 instead of 3). -/
def modelWrongGoal : WModel :=
  ⟨theoryEx, 2, [true, true, true, false]⟩

/-- Model mutation (e): changed embedded theory. -/
def modelChangedTheory : WModel :=
  ⟨theoryChanged, 3, [true, true, true, false]⟩

/-- Model mutation (f): false value at atom 2, breaking the rule
[0,1] → 2 whose premises are both true. -/
def modelFalseAt2 : WModel :=
  ⟨theoryEx, 3, [true, true, false, false]⟩

/-! ## Positive controls (accepted by both checkers) -/

example : WitnessedDifference.ExecutableReasoning.checkProof
    theoryEx 2 proofEx = true := by decide

example : WitnessedReasoning.Executable.checkProof
    (translateTheory theoryEx) 2 (translateProof proofEx) = true := by decide

example : WitnessedDifference.ExecutableReasoning.checkCountermodel
    theoryEx 3 modelEx = true := by decide

example : WitnessedReasoning.Executable.checkCountermodel
    (translateTheory theoryEx) 3 (translateModel modelEx) = true := by decide

/-! ## Negative controls: proof mutations (rejected by both checkers) -/

example : WitnessedDifference.ExecutableReasoning.checkProof
    theoryEx 2 proofSwapped = false := by decide

example : WitnessedReasoning.Executable.checkProof
    (translateTheory theoryEx) 2 (translateProof proofSwapped) = false := by decide

example : WitnessedDifference.ExecutableReasoning.checkProof
    theoryEx 2 proofWrongGoal = false := by decide

example : WitnessedReasoning.Executable.checkProof
    (translateTheory theoryEx) 2 (translateProof proofWrongGoal) = false := by decide

example : WitnessedDifference.ExecutableReasoning.checkProof
    theoryEx 2 proofChangedTheory = false := by decide

example : WitnessedReasoning.Executable.checkProof
    (translateTheory theoryEx) 2 (translateProof proofChangedTheory) = false := by decide

/-! ## Negative controls: model mutations (rejected by both checkers) -/

example : WitnessedDifference.ExecutableReasoning.checkCountermodel
    theoryEx 3 modelWrongGoal = false := by decide

example : WitnessedReasoning.Executable.checkCountermodel
    (translateTheory theoryEx) 3 (translateModel modelWrongGoal) = false := by decide

example : WitnessedDifference.ExecutableReasoning.checkCountermodel
    theoryEx 3 modelChangedTheory = false := by decide

example : WitnessedReasoning.Executable.checkCountermodel
    (translateTheory theoryEx) 3 (translateModel modelChangedTheory) = false := by decide

example : WitnessedDifference.ExecutableReasoning.checkCountermodel
    theoryEx 3 modelFalseAt2 = false := by decide

example : WitnessedReasoning.Executable.checkCountermodel
    (translateTheory theoryEx) 3 (translateModel modelFalseAt2) = false := by decide

/-! ## The soundness targets applied to the positive controls -/

example : WitnessedDifference.WitnessedReasoning.Derivable
    theoryEx.abstract 2 :=
  proof_sound (T := theoryEx) (goal := 2) (p := proofEx) (by decide)

example : ¬ WitnessedDifference.WitnessedReasoning.Derivable
    theoryEx.abstract 3 :=
  countermodel_sound (T := theoryEx) (goal := 3) (m := modelEx) (by decide)

end WdpReasoningChecks

/-! ## Axiom audit for the five A1 targets -/

#print axioms AlephIR.WdpReasoning.derivable_iff
#print axioms AlephIR.WdpReasoning.proof_sound
#print axioms AlephIR.WdpReasoning.countermodel_sound
#print axioms AlephIR.WdpReasoning.proof_agrees
#print axioms AlephIR.WdpReasoning.countermodel_agrees
