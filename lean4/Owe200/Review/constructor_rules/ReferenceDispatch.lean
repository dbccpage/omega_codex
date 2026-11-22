import ConstructorDispatch

namespace Owe200.ConstructorRules.Native
open Lean

private def row (info : RecursorVal) (ls : List Level) (recArgs : Array Expr) (m : Expr) : Option Expr :=
  match Lean4Lean.getRecRuleFor info m with
  | none => none
  | some r =>
    if r.nfields > m.getAppArgs.size then none else
    if ls.length != info.levelParams.length then none else
    let f := mkAppRange (r.rhs.instantiateLevelParams info.levelParams ls) 0 info.getFirstIndexIdx recArgs
    let g := mkAppRange f (m.getAppArgs.size-r.nfields) m.getAppArgs.size m.getAppArgs
    if info.getMajorIdx+1 < recArgs.size then some (mkAppRange g (info.getMajorIdx+1) recArgs.size recArgs) else some g

private theorem row_eq (info ls recArgs m) :
    row info ls recArgs m = (select info ls recArgs m).map Selection.raw := by
  unfold row select
  cases h : Lean4Lean.getRecRuleFor info m with
  | none => rfl
  | some r =>
    by_cases hf : r.nfields > m.getAppArgs.size <;> by_cases hl : ls.length = info.levelParams.length <;>
      by_cases he : info.getMajorIdx+1 < recArgs.size <;> simp [hf,hl,he,Selection.raw,Selection.base]

/-- Once the recursor and its major are found, this is a factorization of the
    pinned executable for arbitrary pure normalization and comparison callbacks. -/
theorem reference_step (env : Kernel.Environment) (e : Expr) (whnf infer : Expr → Expr) (cmp : Expr → Expr → Bool)
    {c ls info major} (head : e.getAppFn = .const c ls) (found : env.find? c = some (.recInfo info))
    (present : e.getAppArgs[info.getMajorIdx]? = some major) :
    Lean4Lean.inductiveReduceRec (m := Id) env e whnf infer cmp =
      (select info ls e.getAppArgs (prepare env info major whnf infer cmp)).map Selection.raw := by
  rw [← row_eq]
  cases k : info.k <;>
    simp only [Lean4Lean.inductiveReduceRec,head,found,present,k, Bool.false_eq_true,if_true,if_false,prepare,Id.run,pure,bind]
  all_goals
    generalize whnf _ = exposed
    cases exposed
    case lit l => cases l <;> simp [row] <;> split <;> simp_all <;> split <;> simp_all
    all_goals simp [row] <;> split <;> simp_all <;> split <;> simp_all

#print axioms reference_step
end Owe200.ConstructorRules.Native
