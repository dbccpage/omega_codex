import AlephIR.A4Cases

/-!
EPIC000 A4 — executable controls and axiom audit for the compiled
case results in `AlephIR.A4Cases`.

Run from `fm/lean`:
  lake env lean ../../omega_engine/alephir/tests/A4CaseChecks.lean

The headline verdicts are re-checked here by `decide` (a wrong verdict
fails this file), the two answers are re-derived through the A1 bridge
soundness theorems, and `#print axioms` audits the bridge theorems and
the two case-answer theorems.

AuthorityEffect: None.
-/

open AlephIR.WdpReasoning
open AlephIR.A4Cases

namespace A4CaseChecks

/-! ## Headline verdicts, re-checked -/

example : WitnessedDifference.ExecutableReasoning.checkProof
    theoryA 13 proofA = true := by decide

example : WitnessedReasoning.Executable.checkProof
    (translateTheory theoryA) 13 (translateProof proofA) = true := by decide

example : WitnessedDifference.ExecutableReasoning.checkCountermodel
    theoryB 13 modelB = true := by decide

example : WitnessedReasoning.Executable.checkCountermodel
    (translateTheory theoryB) 13 (translateModel modelB) = true := by decide

/-! ## The two answers through the bridge -/

example : WitnessedDifference.WitnessedReasoning.Derivable
    theoryA.abstract 13 :=
  proof_sound (T := theoryA) (goal := 13) (p := proofA) (by decide)

example : ¬ WitnessedDifference.WitnessedReasoning.Derivable
    theoryB.abstract 13 :=
  countermodel_sound (T := theoryB) (goal := 13) (m := modelB) (by decide)

/-! ## One mutation per case, re-checked here (the full battery is in
the compiled module) -/

example : WitnessedDifference.ExecutableReasoning.checkProof
    theoryA 13 proofACorruptStep = false := by decide

example : WitnessedReasoning.Executable.checkCountermodel
    (translateTheory theoryB) 13 (translateModel modelBFlip2) = false := by decide

end A4CaseChecks

/-! ## Axiom audit -/

#print axioms AlephIR.WdpReasoning.derivable_iff
#print axioms AlephIR.WdpReasoning.proof_sound
#print axioms AlephIR.WdpReasoning.countermodel_sound
#print axioms AlephIR.WdpReasoning.proof_agrees
#print axioms AlephIR.WdpReasoning.countermodel_agrees
#print axioms AlephIR.A4Cases.caseA_derivable
#print axioms AlephIR.A4Cases.caseB_not_derivable
#print axioms AlephIR.A4Cases.caseA_wdp_proof_accepted
#print axioms AlephIR.A4Cases.caseB_wdp_countermodel_accepted
#print axioms AlephIR.A4Cases.caseA_aleph_proof_accepted
#print axioms AlephIR.A4Cases.caseB_aleph_countermodel_accepted
