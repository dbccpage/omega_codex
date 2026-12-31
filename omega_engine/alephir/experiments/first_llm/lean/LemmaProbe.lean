import Lean
/-! Lemma-list probe for the first-LLM factory, derived from Appendix A of the
lemma-reuse plan (load only the target module's imports; the kernel checks the exact
stored statement; axioms limited to propext, Quot.sound, Classical.choice).
It is a stand-in until the lemma-reuse runner is shared.

  lean --run LemmaProbe.lean <attempts.jsonl> <maxHeartbeatsPerStep>

Each input line: {"id", "module", "name", "condition", "lemmas": [..], "mode"}.
mode "full" = steps 1-6, "base" = steps 1-3, "sorry" = the script `sorry` only,
"false" = the statement is the Lean term in field "stmt" (negative control; module
gives the environment). One JSON line out per attempt.
AuthorityEffect: None. -/
open Lean Meta Elab Term Tactic

def okAxioms : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

/-- Run one tactic script on `ty`; on success the kernel checks the proof. -/
def tryScript (ty : Expr) (lps : List Name) (script : String) : MetaM (Bool × String) := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic ("(" ++ script ++ ")")
    | return (false, "parse error")
  try
    let g ← mkFreshExprMVar ty
    let rest ← (Tactic.run g.mvarId! (evalTactic stx)).run' {}
    let v ← instantiateMVars g
    if !rest.isEmpty || v.hasExprMVar || v.hasSorry then return (false, "incomplete")
    let n := `first_llm_probe_target
    addDecl (.thmDecl { name := n, levelParams := lps, type := ty, value := v })
    let ax ← collectAxioms n
    let bad := ax.filter fun a => !okAxioms.contains a
    return (bad.isEmpty, if bad.isEmpty then "ok" else s!"axioms {bad}")
  catch e => return (false, (← e.toMessageData.toString))

structure Step where
  label : String
  script : String

def steps (mode : String) (ls : Array String) : Array Step := Id.run do
  if mode == "sorry" then return #[⟨"sorry", "sorry"⟩]
  let mut out : Array Step := #[⟨"simp", "intros; simp"⟩, ⟨"omega", "intros; omega"⟩, ⟨"grind", "intros; grind"⟩]
  if mode == "base" || ls.isEmpty then return out
  for l in ls do out := out.push ⟨s!"apply {l}", s!"intros; apply {l} <;> assumption"⟩
  let j := ", ".intercalate ls.toList
  out := out.push ⟨"simp[L]", s!"intros; simp [{j}]"⟩
  out := out.push ⟨"grind[L]", s!"intros; grind [{j}]"⟩
  if ls.size > 1 then
    for l in ls do
      out := out.push ⟨s!"simp[{l}]", s!"intros; simp [{l}]"⟩
      out := out.push ⟨s!"grind[{l}]", s!"intros; grind [{l}]"⟩
  return out

def jStr (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

unsafe def loadModule (mod : Name) : IO (Environment × Std.HashMap Name ConstantInfo) := do
  let f ← findOLean mod
  let mut data := (← readModuleData f).1
  let priv := f.addExtension "private"
  if ← priv.pathExists then
    let parts ← readModuleDataParts #[f, f.addExtension "server", priv]
    data := (parts.back?.map (·.1)).getD data
  enableInitializersExecution
  let env ← importModules (data.imports.map fun i => { module := i.module, importAll := true }) {} (loadExts := true)
  let mut m : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do m := m.insert c.name c
  return (env, m)

unsafe def runAttempt (env : Environment) (consts : Std.HashMap Name ConstantInfo) (hb : Nat) (j : Json) : IO Json := do
  let id := jStr j "id"
  let mode := jStr j "mode"
  let name := (jStr j "name").toName
  let lemmasIn : Array String := ((j.getObjValAs? (Array String) "lemmas").toOption.getD #[])
  let mut kept : Array String := #[]
  let mut dropped : Array String := #[]
  for l in lemmasIn do
    if env.contains l.toName && l.toName != name then kept := kept.push l else dropped := dropped.push l
  let base := [("id", toJson id), ("condition", toJson (jStr j "condition")), ("mode", toJson mode),
    ("lemmas_kept", toJson kept), ("lemmas_dropped", toJson dropped)]
  let ctx : Core.Context := { fileName := "first_llm_probe", fileMap := default, maxHeartbeats := hb * 1000 }
  -- the statement
  let tyRes : Except String (Expr × List Name) ← do
    if mode == "false" then
      let act : TermElabM Expr := do
        let .ok stx := Parser.runParserCategory (← getEnv) `term (jStr j "stmt") | throwError "parse"
        let e ← elabType stx; synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
      try
        let (e, _) ← ((act.run' {}).run' {}).toIO ctx { env := env }
        pure (.ok (e, []))
      catch e => pure (.error (toString e))
    else
      match consts.get? name with
      | some (.thmInfo t) =>
        if env.contains t.name then pure (.error "own-name-visible")
        else if t.type.getUsedConstants.any (!env.contains ·) then pure (.error "statement-not-usable")
        else pure (.ok (t.type, t.levelParams))
      | _ => pure (.error "target-not-found")
  match tyRes with
  | .error why => return Json.mkObj (base ++ [("outcome", toJson "setup-failure"), ("why", toJson why)])
  | .ok (ty, lps) =>
    let mut timings : Array Json := #[]
    for s in steps mode kept do
      let t0 ← IO.monoMsNow
      let (ok, why) ← try
          let (r, _) ← ((tryScript ty lps s.script).run').toIO ctx { env := env }
          pure r
        catch e => pure (false, toString e)
      let dt := (← IO.monoMsNow) - t0
      timings := timings.push (Json.mkObj [("step", toJson s.label), ("ms", toJson dt)])
      if ok then
        return Json.mkObj (base ++ [("outcome", toJson "proved"), ("step", toJson s.label), ("timings", Json.arr timings)])
      if (why.splitOn "(kernel)").length > 1 then
        return Json.mkObj (base ++ [("outcome", toJson "kernel-rejected"), ("step", toJson s.label), ("why", toJson why), ("timings", Json.arr timings)])
    return Json.mkObj (base ++ [("outcome", toJson "failed"), ("timings", Json.arr timings)])

unsafe def main : List String → IO Unit
  | [file, hbStr] => do
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let hb := hbStr.toNat!
    let mut groups : Std.HashMap String (Array Json) := {}
    let mut order : Array String := #[]
    for line in (← IO.FS.lines file) do
      if line.trimAscii.toString.isEmpty then continue
      match Json.parse line with
      | .error e => IO.eprintln s!"bad line: {e}"
      | .ok j =>
        let m := jStr j "module"
        if !groups.contains m then order := order.push m
        groups := groups.insert m ((groups.getD m #[]).push j)
    for m in order do
      let res ← (try pure (some (← loadModule m.toName)) catch e => do
        IO.eprintln s!"load {m}: {e}"; pure none)
      for j in groups.getD m #[] do
        match res with
        | none => IO.println (Json.compress (Json.mkObj [("id", toJson (jStr j "id")), ("condition", toJson (jStr j "condition")), ("outcome", toJson "setup-failure"), ("why", toJson "module-load")]))
        | some (env, consts) =>
          IO.println (Json.compress (← runAttempt env consts hb j))
        (← IO.getStdout).flush
  | _ => IO.eprintln "usage: lean --run LemmaProbe.lean <attempts.jsonl> <maxHeartbeatsPerStep>"
