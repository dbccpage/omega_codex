import ForkSource
import ForkIndependence

namespace Owe200.ForkSets.Logic.Native

open Lean Lean4Lean Owe200.DeclarationBridge Owe200.CorrectedHost Owe200.TargetEnvironment

private def checkBinders (env : Environment) (ctx : List Binding) (n : Nat) (l r A : Expr) : Bool :=
  match n, l, r, A with
  | k+1, .lam _ B l _, .lam _ D r _, .forallE _ T A _ =>
    let id : FVarId := ⟨Name.num `arg k⟩
    let x := Expr.fvar id
    B == D && B == T && checkBinders env (ctx ++ [⟨id, T, none⟩]) k
      (l.instantiate1 x) (r.instantiate1 x) (A.instantiate1 x)
  | 0, l, r, A => observes env [] ctx l r A
  | _, _, _, _ => false

run_cmd do
  unless correctVersion do throwError "Expected corrected Lean 4.33.1"
  let seed := (← mkEmptyEnvironment 0).toKernelEnv
  unless seed.header.trustLevel == 0 && seed.constants.toList.isEmpty && !seed.quotInit do
    throwError "Expected an empty trust-zero kernel"
  let some kernel := replay seed (Logic.formers ++ definitions) | throwError "Source replay failed"
  let env := Environment.ofKernelEnv kernel
  let some (.recInfo emptyRec) := kernel.find? ``False.rec | throwError "Missing False.rec"
  let some (.recInfo orRec) := kernel.find? ``Or.rec | throwError "Missing Or.rec"
  unless emptyRec.all == [``False] && emptyRec.levelParams.length == 1 && !emptyRec.isUnsafe &&
      emptyRec.numParams == 0 && emptyRec.numIndices == 0 && emptyRec.numMotives == 1 &&
      emptyRec.numMinors == 0 && emptyRec.rules.isEmpty &&
      decide (lower emptyRec.levelParams emptyRec.type = some falseHeader.type) &&
      orRec.all == [``Or] && orRec.levelParams.isEmpty && !orRec.isUnsafe && orRec.numParams == 2 &&
      orRec.numIndices == 0 && orRec.numMotives == 1 && orRec.numMinors == 2 && orRec.rules.length == 2 &&
      decide (lower [] orRec.type = some orHeader.type) do
    throwError "A generated recursor differs from the interpreted signature"
  logInfo "False.rec and Or.rec match the realized dependent headers in the empty-start replay"
  for (b, redex, branch, ctor) in [(false, ``onLeft, ``leftBranch, ``Or.inl),
      (true, ``onRight, ``rightBranch, ``Or.inr)] do
    let .thmInfo l ← getConstInfo redex | throwError "Missing redex"
    let .thmInfo r ← getConstInfo branch | throwError "Missing branch"
    let some rule := orRec.rules.find? (·.ctor == ctor) | throwError "Missing rule for {ctor}"
    unless rule.nfields == 1 && decide (lower [] rule.rhs = some (computation b).rhs) &&
        decide (lower [] l.value = some (computation b).lhs) && decide (lower [] l.type = some (computation b).type) &&
        observes env [] [] l.value r.value l.type && checkBinders env [] 6 l.value r.value l.type do
      throwError "Native stored branch or typed equation differs for {ctor}"
    logInfo m!"{ctor}: the stored branch, closed equation and open six-binder equation agree"
  for weak in [false, true] do
    let n := name weak
    let some (.defnInfo d) := kernel.find? n | throwError "Missing published definition"
    unless d.levelParams.isEmpty && decide (lower [] d.value = some (.forallE (.sort .zero) (instanceBody weak))) &&
        observes env [] [] (.const n []) d.value (.sort .zero) do
      throwError "The published formula or its typed unfolding differs for {n}"
    logInfo m!"{n}: the corrected typed unfolding matches the interpreted formula"
    let negated := mkApp (mkConst ``Not) (mkConst n)
    let toFalse := mkForall .anonymous .default (mkConst n) (mkConst ``False)
    unless decide (lower [] negated = some (.app (.const ``Not []) (.const n []))) &&
        observes env [] [] negated toFalse (.sort .zero) do
      throwError "The translated object negation or its typed unfolding differs for {n}"
    logInfo m!"Not {n}: corrected typed unfolding to the function type into False"

end Owe200.ForkSets.Logic.Native
