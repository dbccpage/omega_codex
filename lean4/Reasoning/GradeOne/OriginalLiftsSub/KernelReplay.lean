import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Elab.Command
import Reasoning.GradeOne.OriginalLiftsSub.Audit

open Lean Elab Command

/- Check the full terms from the imported modules in an empty kernel environment.
   Include every member and constructor of a mutual inductive block. -/
private def proofClosure (env : Kernel.Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut found := {}
  let mut todo := roots
  repeat
    let n :: rest := todo | break
    todo := rest
    if found.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"missing constant {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe or partial constant {n}"
    if ci.isAxiom && n != `propext && n != `Quot.sound then
      throw <| IO.userError s!"axiom outside the allowlist: {n}"
    found := found.insert n ci
    todo := ci.getUsedConstantsAsSet.toList ++ todo
    match ci with
    | .inductInfo ind => todo := ind.all ++ ind.ctors ++ todo
    | .ctorInfo ctor => todo := ctor.induct :: todo
    | .quotInfo _ => todo := `Eq :: todo
    | _ => pure ()
  return found

run_cmd
  let roots := [`Rat.normalize.reduced, `Rat.sub, `admits, `not_lt_of_gt,
    `guardrail_rejects_before_primary, `primary_decrease_accepts,
    `primary_increase_rejects, `secondary_increase_rejects,
    `Reasoning.GradeOne.OriginalLiftsSub.subFieldsProp, `Reasoning.GradeOne.OriginalLiftsSub.sub_fields,
    `Reasoning.GradeOne.OriginalLiftsSub.prop4640, `Reasoning.GradeOne.OriginalLiftsSub.prop4643,
    `Reasoning.GradeOne.OriginalLiftsSub.prop4644, `Reasoning.GradeOne.OriginalLiftsSub.prop4645]
  let constants ← proofClosure (← getEnv).toKernelEnv roots
  let checked ← (← mkEmptyEnvironment).replay constants
  for n in roots do
    unless (checked.toKernelEnv.find? n).isSome do throwError "kernel did not recheck {n}"
  logInfo m!"kernel rechecked {roots.length} roots from {constants.size} declarations"
