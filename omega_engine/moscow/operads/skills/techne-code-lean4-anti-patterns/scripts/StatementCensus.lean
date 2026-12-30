import Lean
open Lean Meta

/-!
Statement shapes that a build and an axiom census both accept.

AuthorityEffect: None.

Usage: `LEAN_PATH=<oleans> lean --run StatementCensus.lean MODULE [MODULE ...]`

Reads the elaborated types of the theorems of the named modules and prints one JSON object per
flagged theorem. Exit 0 when nothing is flagged, 1 when something is, 2 on a usage or import error.
A flag is a lead for a reader. No flag does not mean that a statement says what its text says.

* `AP_LN_006` the conclusion equates two proofs of one proposition, so proof irrelevance proves it.
* `AP_LN_007` the name ends in `_iff` and the conclusion holds no `↔` and no `=`.
* `AP_LN_008` the conclusion denies that any Boolean function decides a predicate of its own inputs.
  With classical logic one always exists, so the hypotheses cannot all hold.
-/

namespace StatementCensus

/-- `¬ ∃ d, ∀ x …, d x … = true ↔ P x …`, where the inputs of `d` are distinct bound variables, `P`
does not mention `d`, and `P` depends on no bound variable that `d` does not receive. Only then is
`fun x … => decide (P x …)` a witness against the conclusion. -/
def deniesEveryDecider (concl : Expr) : MetaM Bool := do
  let some body := concl.not? | return false
  let body ← whnfR body
  unless body.isAppOfArity ``Exists 2 do return false
  let .lam _ ty b _ := body.appArg! | return false
  unless ← forallTelescope ty fun xs r => return !xs.isEmpty && r.isConstOf ``Bool do return false
  withLocalDeclD `d ty fun d => do
    forallTelescope (b.instantiate1 d) fun xs r => do
      unless r.isAppOfArity ``Iff 2 do return false
      let ok (call pred : Expr) : Bool := Id.run do
        let some (_, l, v) := call.eq? | return false
        unless l.getAppFn == d && (v.isConstOf ``true || v.isConstOf ``false) do return false
        let args := l.getAppArgs
        unless args.all xs.contains && args.toList.eraseDups.length == args.size do return false
        return !pred.containsFVar d.fvarId! &&
          xs.all fun x => args.contains x || !pred.containsFVar x.fvarId!
      return ok (r.getArg! 0) (r.getArg! 1) || ok (r.getArg! 1) (r.getArg! 0)

def flags (name : Name) (type : Expr) : MetaM (List String) :=
  withReducible <| forallTelescope type fun _ concl => do
    let mut out := []
    if let some (α, _, _) := concl.eq? then
      if ← isProp α then out := "AP_LN_006" :: out
    if name.getString!.endsWith "_iff" then
      unless (concl.find? fun e => e.isConstOf ``Iff || e.isConstOf ``Eq).isSome do
        out := "AP_LN_007" :: out
    if ← deniesEveryDecider concl then out := "AP_LN_008" :: out
    return out.reverse

def census (mods : Array Name) : CoreM Nat := do
  let env ← getEnv
  let mut hits := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | throwError "module {m} is not imported"
    for c in env.header.moduleData[idx.toNat]!.constNames do
      if c.isInternalDetail then continue
      let some (.thmInfo info) := env.find? c | continue
      let fs ← (flags c info.type).run'
      unless fs.isEmpty do
        hits := hits + 1
        IO.println (Json.mkObj [("module", toJson m.toString), ("name", toJson c.toString),
          ("flags", toJson fs)]).compress
  return hits

end StatementCensus

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: StatementCensus MODULE [MODULE ...]"; return 2
  try
    initSearchPath (← findSysroot)
    let mods := (args.map String.toName).toArray
    let env ← importModules (mods.map fun m => { module := m }) {}
    let ctx : Core.Context := { fileName := "<census>", fileMap := default, maxHeartbeats := 0 }
    let (n, _) ← (StatementCensus.census mods).toIO ctx { env }
    return if n == 0 then 0 else 1
  catch e => IO.eprintln (toString e); return 2
