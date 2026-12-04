import Lean
import Reasoning.GradeOne.OriginalRationalGates

namespace Reasoning.GradeOne.Remaining.RationalGateChoiceAudit
open Lean

-- Start from the supplied constants and return a shortest dependency path to choice.
-- For a theorem signature the caller supplies only constants occurring in its type.
partial def pathToChoice (start : Array Name) : CoreM (List Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut paths := start.toList.map (fun n => [n])
  while !paths.isEmpty do
    let mut next := []
    for path in paths do
      let n := path.head!
      if n == ``Classical.choice then return path.reverse
      unless seen.contains n do
        seen := seen.insert n
        if let some ci := env.find? n then
          if (← collectAxioms n).contains ``Classical.choice then
            for k in ci.getUsedConstantsAsSet.toList do
              unless seen.contains k do next := (k :: path) :: next
    paths := next.reverse
  return []

run_cmd do
  for (row, n) in [
      ("OWE-4640", ``guardrail_rejects_before_primary),
      ("OWE-4643", ``primary_decrease_accepts),
      ("OWE-4644", ``primary_increase_rejects),
      ("OWE-4645", ``secondary_increase_rejects),
      ("OWE-4649", ``collapsed_pair_passes),
      ("OWE-4650", ``deletion_shaped_passes),
      ("OWE-4653", ``lift_accepts),
      ("OWE-4654", ``lift_rejects),
      ("OWE-4655", ``lower_xi_in_score_tie),
      ("OWE-4657", ``name_orders_exact_tie),
      ("OWE-4658", ``outside_eps_loses),
      ("OWE-4659", ``ratio_infinite_rejects),
      ("OWE-4660", ``ratio_positive_admits),
      ("OWE-4661", ``ratio_positive_rejects),
      ("OWE-4662", ``tearing_after_descent)] do
    let some ci := (← getEnv).find? n | throwError "missing {n}"
    let mut deps := #[]
    for c in ci.type.getUsedConstants do
      if (← Elab.Command.liftCoreM (collectAxioms c)).contains ``Classical.choice then deps := deps.push c
    let path ← Elab.Command.liftCoreM (pathToChoice deps)
    logInfo m!"{row} {n} | {deps} | {path}"

#print axioms Rat
#print axioms Rat.blt
#print axioms Rat.add
#print axioms Rat.sub
#print axioms Rat.mul
#print axioms Rat.div
#print axioms Rat.inv
#print axioms Rat.ofInt
#print axioms half
#print axioms Gate
#print axioms Scored
#print axioms descentOk
#print axioms better

run_cmd do
  for n in [``String.instLT,``better,``half,``Rat.div,``Rat.normalize.reduced,``Rat.mul,``Rat.add,``Rat.sub] do
    let path ← Elab.Command.liftCoreM (pathToChoice #[n])
    logInfo m!"{n}: {String.intercalate " → " (path.map toString)}"

theorem rflControl (r : Rat) : ratioAdmits 0 0 r = ratioAdmits 0 0 r := rfl
#print axioms rflControl

-- On the named zero geometry/curvature inputs, the selected branch only tests the ceiling.
def reducedCollapsed (rMax : Rat) : Bool := !(decide (rMax ≤ 0))

theorem reducedPasses (rMax : Rat) (h : 0 < rMax) : reducedCollapsed rMax = true := by
  change (Rat.blt 0 rMax = true) at h
  unfold reducedCollapsed
  change (!decide (Rat.blt 0 rMax = false)) = true
  rw [h]
  rfl

theorem sameOutput (rMax : Rat) : ratioAdmits 0 0 rMax = reducedCollapsed rMax := by
  unfold ratioAdmits reducedCollapsed
  have z : decide ((0 : Rat) < 0) = false := by decide
  simp only [z, Bool.false_or, decide_true, if_true, decide_eq_true_eq]
  cases h : decide (rMax ≤ 0) <;> simp [h] at *

theorem exactReplay (rMax : Rat) (h : 0 < rMax) : ratioAdmits 0 0 rMax = true :=
  (sameOutput rMax).trans (reducedPasses rMax h)

#print axioms reducedPasses
#print axioms sameOutput
#print axioms exactReplay

end Reasoning.GradeOne.Remaining.RationalGateChoiceAudit
