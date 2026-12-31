import Lean
/-! Lemma-reuse experiment runner. Lean 4.35.0 only. AuthorityEffect: None.

Grown from Appendix A of `docs/experiments/lemma-reuse-experiment-plan.md`.
For one module M it imports only M's own imports (never M), reads target statements
from M's stored file, runs the fixed step list of section 7 and kernel-checks every
proof against the exact stored statement.

  lean --run Runner.lean census <Module>
  lean --run Runner.lean run <job.json>

Output: one JSON object per line on stdout, flushed per line. A line
`{"event":"start",...}` precedes every target so a supervisor can tell which
target was running when it killed a stuck process. -/
open Lean Meta Elab Term Tactic

namespace LemmaReuse

/-- CPU milliseconds of the calling thread (utime + stime, 100 Hz ticks). -/
def cpuMs : IO Nat := do
  let s ← IO.FS.readFile "/proc/thread-self/stat"
  let after := (s.splitOn ") ").getLast!
  let fs := (after.splitOn " ").toArray
  return (fs[11]!.toNat! + fs[12]!.toNat!) * 10

/-- Peak resident memory of the process in kB (VmHWM). -/
def peakKb : IO Nat := do
  let s ← IO.FS.readFile "/proc/self/status"
  for l in s.splitOn "\n" do
    if l.startsWith "VmHWM:" then
      return ((l.drop 6).trimAscii.takeWhile Char.isDigit).toString.toNat!
  return 0

def emit (j : Json) : IO Unit := do
  let o ← IO.getStdout
  o.putStrLn j.compress
  o.flush

def allowedAxioms : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]

structure Step where
  label : String
  script : String
  deriving Inhabited

structure StepOut where
  label : String
  ok : Bool
  cpuMs : Nat
  why : String
  axioms : Array Name := #[]
  script : String := ""
  deriving Inhabited

def StepOut.json (s : StepOut) : Json :=
  Json.mkObj [("step", s.label), ("ok", s.ok), ("cpu_ms", s.cpuMs), ("script", if s.ok then s.script else ""),
    ("why", if s.why.length > 300 then (s.why.take 300).toString else s.why),
    ("axioms", toJson (s.axioms.map toString))]

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Run one tactic script on a fresh goal `ty`, then kernel-check the closed proof
against `ty` exactly and list its axioms. `hb` is the step's heartbeat limit in
thousands, as for `maxHeartbeats`. -/
def runScript (env : Environment) (lps : List Name) (ty : Expr) (label script : String)
    (hb : Nat) : IO StepOut := do
  let act : MetaM (Bool × String × Array Name) := do
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic ("(" ++ script ++ ")")
      | return (false, "parse error", #[])
    try
      let g ← mkFreshExprMVar ty
      let rest ← (Tactic.run g.mvarId! (evalTactic stx)).run' {}
      let v ← instantiateMVars g
      if !rest.isEmpty then return (false, "incomplete: goals left", #[])
      if v.hasExprMVar then return (false, "incomplete: metavariables", #[])
      if v.hasSorry then return (false, "incomplete: sorry", #[])
      let n := `lemma_reuse_target
      try
        addDecl (.thmDecl { name := n, levelParams := lps, type := ty, value := v })
      catch e => return (false, "(kernel) " ++ (← e.toMessageData.toString), #[])
      let ax ← collectAxioms n
      let bad := ax.filter fun a => !allowedAxioms.contains a
      return (bad.isEmpty, if bad.isEmpty then "" else s!"axioms {bad}", ax)
    catch e => return (false, (← e.toMessageData.toString), #[])
  let opts : Options := ({} : Options)
    |>.setBool `Elab.async false
    |>.set `maxHeartbeats hb
  let ihb ← IO.getNumHeartbeats
  let ctx : Core.Context := { fileName := "lemma_reuse", fileMap := default, options := opts, maxHeartbeats := hb * 1000, initHeartbeats := ihb }
  let c0 ← cpuMs
  let (ok, why, ax) ← try
      let (r, _) ← (act.run').toIO ctx { env := env }
      pure r
    catch e => pure (false, toString e, #[])
  let c1 ← cpuMs
  return { label, ok, cpuMs := c1 - c0, why, axioms := ax, script }

def nameStr (n : Name) : String := n.toString (escape := true)

def unknownConst (s : StepOut) : Bool :=
  !s.ok && (contains s.why "Unknown constant" || contains s.why "unknown constant")

/-- Load M's imports (never M) and M's own constants. -/
unsafe def loadModule (mod : Name) (support : Array Name := #[]) :
    IO (Environment × Array ConstantInfo × Array Import) := do
  let f ← findOLean mod
  let mut data := (← readModuleData f).1
  let priv := f.addExtension "private"
  if ← priv.pathExists then
    let parts ← readModuleDataParts #[f, f.addExtension "server", priv]
    data := (parts.back?.map (·.1)).getD data
  let imps := data.imports.map fun i => { module := i.module, importAll := true }
  let imps := imps ++ (support.filter (· != mod)).map fun m => { module := m, importAll := true }
  let env ← importModules imps {} (loadExts := true)
  return (env, data.constants, data.imports)

/-- census: every non-internal theorem of M, whether it is usable as a target. -/
unsafe def census (mod : Name) : IO Unit := do
  let (env, consts, _) ← loadModule mod
  for c in consts do
    let .thmInfo t := c | continue
    if t.name.isInternal then continue
    let missing := t.type.getUsedConstants.filter (!env.contains ·)
    emit <| Json.mkObj [("event", "census"), ("module", toString mod),
      ("name", toString t.name), ("self_in_env", env.contains t.name),
      ("missing", toJson (missing.map toString)), ("usable", !env.contains t.name && missing.isEmpty)]

structure Cond where
  name : String
  candidates : Array Name
  /-- For a random condition: the retrieved condition whose surviving lemmas it matches. -/
  matchName : String := ""
  pools : Array (Array Name) := #[]
  quarters : NameMap Nat := {}

/-- One step of the recipe. `tactic` names the base tactic the step depends on ("" = none). -/
structure Tmpl where
  label : String
  tactic : String
  script : String

/-- The recipe comes from the job file, so tuning on development targets never edits this code.
`base` steps use no lemma; `perLemma` scripts hold `{l}`; `joined` scripts hold `{ls}`. -/
structure Recipe where
  base : Array Tmpl
  perLemma : Array Tmpl
  joined : Array Tmpl

/-- Run the conditions for one goal. Base steps do not depend on lemmas, so they run
once and their result and CPU time are charged identically to every condition. -/
def runGoal (env : Environment) (lps : List Name) (ty : Expr) (conds : Array Cond) (rc : Recipe)
    (hb budget maxLemmas : Nat) (offTactics : Array String) (base : Json) : IO Unit := do
  let mut baseSteps : Array StepOut := #[]
  let mut off := offTactics
  let mut baseCpu := 0
  for t in rc.base do
    if t.tactic != "" && off.contains t.tactic then continue
    let s ← runScript env lps ty t.label t.script hb
    baseSteps := baseSteps.push s
    baseCpu := baseCpu + s.cpuMs
    -- a base tactic that meets a missing constant is off for this target in every condition (section 7)
    if unknownConst s && t.tactic != "" then off := off.push t.tactic
    if s.ok || baseCpu > budget then break
  let baseOk := baseSteps.any (·.ok)
  -- lemmas each condition kept after filtering, and their size quarters
  let mut kept : Array (String × Array Nat) := #[]
  for cond in conds do
    let mut steps := baseSteps
    let mut charged := baseCpu
    let mut proved := baseOk && charged ≤ budget
    let mut timedOut := !proved && charged > budget
    let mut dropsMissing : Array String := #[]
    let mut dropsLeak : Array String := #[]
    let mut leakMs := 0
    let mut lemmas : Array Name := #[]
    let mut simpOk : Array Name := #[]
    let mut grindOk : Array Name := #[]
    let mut usabilityMs := 0
    let mut setupHit := false
    if !baseOk && cond.name != "N" then
      -- leak rule: drop lemmas that close the goal by `exact` alone; not charged.
      -- A random condition draws one lemma per surviving matched lemma, from the same quarter.
      let want := if cond.matchName == "" then #[] else
        ((kept.find? (·.1 == cond.matchName)).map (·.2)).getD #[]
      for q in want do
        for l in cond.pools.getD q #[] do
          if lemmas.contains l then continue
          if !env.contains l then dropsMissing := dropsMissing.push (toString l); continue
          let s ← runScript env lps ty "leak" s!"exact {nameStr l}" hb
          leakMs := leakMs + s.cpuMs
          if s.ok then dropsLeak := dropsLeak.push (toString l)
          else
            lemmas := lemmas.push l
            break
      for l in cond.candidates do
        if lemmas.size ≥ maxLemmas then break
        if !env.contains l then dropsMissing := dropsMissing.push (toString l); continue
        let s ← runScript env lps ty "leak" s!"exact {nameStr l}" hb
        leakMs := leakMs + s.cpuMs
        if s.ok then dropsLeak := dropsLeak.push (toString l) else lemmas := lemmas.push l
      kept := kept.push (cond.name, lemmas.filterMap (cond.quarters.find? ·))
      -- usability: one lemma at a time, charged
      for l in lemmas do
        if timedOut then break
        if !off.contains "simp" then
          let s ← runScript env [] (Lean.mkConst ``True) "use-simp" s!"simp [{nameStr l}]" hb
          usabilityMs := usabilityMs + s.cpuMs; charged := charged + s.cpuMs
          if s.ok then simpOk := simpOk.push l
        if !off.contains "grind" then
          let s ← runScript env [] (Lean.mkConst ``True) "use-grind" s!"grind [{nameStr l}]" hb
          usabilityMs := usabilityMs + s.cpuMs; charged := charged + s.cpuMs
          if s.ok then grindOk := grindOk.push l
        if charged > budget then timedOut := true
      -- one lemma at a time
      for t in rc.perLemma do
        if t.tactic != "" && off.contains t.tactic then continue
        for l in lemmas do
          if proved || timedOut then break
          let s ← runScript env lps ty t.label (t.script.replace "{l}" (nameStr l)) hb
          steps := steps.push s; charged := charged + s.cpuMs
          if unknownConst s then setupHit := true
          if charged > budget then timedOut := true
          else if s.ok then proved := true
      -- all usable lemmas together
      for t in rc.joined do
        let xs := if t.tactic == "grind" then grindOk else simpOk
        if proved || timedOut || xs.isEmpty || off.contains t.tactic then continue
        let ls := ", ".intercalate (xs.toList.map nameStr)
        let s ← runScript env lps ty t.label (t.script.replace "{ls}" ls) hb
        steps := steps.push s; charged := charged + s.cpuMs
        if unknownConst s then setupHit := true
        if charged > budget then timedOut := true
        else if s.ok then proved := true
    let kernelBad := !proved && steps.any (fun s => contains s.why "(kernel)")
    let outcome :=
      if proved then "proved" else if timedOut then "timeout"
      else if kernelBad then "kernel-rejected" else if setupHit then "setup-failure" else "failed"
    let winner := (steps.find? (·.ok)).map (·.label)
    let ax := ((steps.find? (·.ok)).map (·.axioms)).getD #[]
    emit <| base.mergeObj <| Json.mkObj [("event", "attempt"), ("condition", cond.name),
      ("candidates", toJson (cond.candidates.map toString)),
      ("lemmas", toJson (lemmas.map toString)),
      ("quarters", toJson (lemmas.filterMap (cond.quarters.find? ·))),
      ("simp_usable", toJson (simpOk.map toString)), ("grind_usable", toJson (grindOk.map toString)),
      ("drops_missing", toJson dropsMissing), ("drops_leak", toJson dropsLeak),
      ("drops_unusable_simp", if off.contains "simp" then 0 else lemmas.size - simpOk.size),
      ("drops_unusable_grind", if off.contains "grind" then 0 else lemmas.size - grindOk.size),
      ("tactics_off", toJson off), ("outcome", outcome), ("step", toJson winner),
      ("cpu_ms", charged), ("usability_ms", usabilityMs), ("leak_filter_ms", leakMs),
      ("axioms", toJson (ax.map toString)), ("peak_kb", ← peakKb),
      ("steps", toJson (steps.map StepOut.json))]

def getStr (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def getNat (j : Json) (k : String) (d : Nat) : Nat := (j.getObjValAs? Nat k).toOption.getD d
def getArr (j : Json) (k : String) : Array Json := (j.getObjValAs? (Array Json) k).toOption.getD #[]

def condsOf (j : Json) : Array Cond :=
  let names (xs : Array Json) := xs.map fun x => (x.getStr?.toOption.getD "").toName
  getArr j "conditions" |>.map fun c =>
    let pools := (getArr c "pools").map fun p => names (p.getArr?.toOption.getD #[])
    let quarters := match (c.getObjVal? "quarters").toOption with
      | some (.obj kv) => kv.toList.foldl (init := ({} : NameMap Nat)) fun m (k, v) =>
          m.insert k.toName (v.getNat?.toOption.getD 0)
      | _ => {}
    { name := getStr c "name", candidates := names (getArr c "candidates"),
      matchName := getStr c "match", pools, quarters }

def recipeOf (j : Json) : Recipe :=
  let r := (j.getObjVal? "recipe").toOption.getD Json.null
  let part (k : String) := (getArr r k).map fun t =>
    { label := getStr t "label", tactic := getStr t "tactic", script := getStr t "script" : Tmpl }
  { base := part "base", perLemma := part "per_lemma", joined := part "joined" }

/-- Which base tactics work at all with these imports (section 7, missing support). -/
def supportProbe (env : Environment) (hb : Nat) : IO (Array String × Json) := do
  let some ty := (do
      let n := Lean.mkConst ``Nat
      let add := fun a b => mkAppN (Lean.mkConst ``HAdd.hAdd [0, 0, 0])
        #[n, n, n, mkAppN (Lean.mkConst ``instHAdd [0]) #[n, Lean.mkConst ``instAddNat], a, b]
      some (mkForall `a .default n (mkForall `b .default n
        (mkAppN (Lean.mkConst ``Eq [1]) #[n, add (.bvar 1) (.bvar 0), add (.bvar 0) (.bvar 1)]))))
    | return (#[], Json.null)
  let mut off := #[]
  let mut info : List (String × Json) := []
  for tac in #["simp", "omega", "grind"] do
    let s ← runScript env [] ty "support" s!"intros; {tac}" hb
    info := info ++ [(tac, Json.mkObj [("ok", toJson s.ok), ("why", toJson ((s.why.take 200).toString))])]
    if unknownConst s then off := off.push tac
  return (off, Json.mkObj info)

unsafe def runJob (path : String) : IO Unit := do
  let job ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let mod := (getStr job "module").toName
  let hb := getNat job "step_heartbeats" 20000
  let budget := getNat job "budget_ms" 10000
  let maxLemmas := getNat job "max_lemmas" 8
  let rc := recipeOf job
  if rc.base.isEmpty then throw <| IO.userError "job has no recipe"
  let skip := (getArr job "skip").filterMap (·.getStr?.toOption)
  let support := (getArr job "support_imports").filterMap (·.getStr?.toOption) |>.map String.toName
  let (env, consts, _) ← loadModule mod support
  let (offMod, supportInfo) ← supportProbe env hb
  emit <| Json.mkObj [("event", "module"), ("module", toString mod), ("support", supportInfo), ("support_imports", toJson (support.map toString)),
    ("tactics_off_module", toJson offMod)]
  let mut byName : NameMap TheoremVal := {}
  for c in consts do
    if let .thmInfo t := c then byName := byName.insert t.name t
  for t in getArr job "targets" do
    let tname := getStr t "target"
    if skip.contains tname then continue
    emit <| Json.mkObj [("event", "start"), ("target", tname)]
    let base := Json.mkObj [("target", tname), ("module", toString mod),
      ("family", getStr t "family"), ("split", getStr t "split")]
    match byName.find? tname.toName with
    | none => emit <| base.mergeObj (Json.mkObj [("event", "attempt"), ("outcome", "setup-failure"),
        ("why", "target not in module")])
    | some tv =>
      if env.contains tv.name then
        emit <| base.mergeObj (Json.mkObj [("event", "attempt"), ("outcome", "setup-failure"),
          ("why", "target name visible in its own environment")])
        continue
      runGoal env tv.levelParams tv.type (condsOf t) rc hb budget maxLemmas offMod base
  -- controls: statements given as source text, elaborated in this environment
  for c in getArr job "controls" do
    let src := getStr c "statement"
    let cid := getStr c "id"
    emit <| Json.mkObj [("event", "start"), ("target", cid)]
    let base := Json.mkObj [("target", cid), ("module", toString mod), ("control", true),
      ("statement", src)]
    let elabStmt : TermElabM Expr := do
      let .ok stx := Parser.runParserCategory (← getEnv) `term src | throwError "parse error"
      let e ← elabTerm stx none
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let ihb ← IO.getNumHeartbeats
    let ctx : Core.Context := { fileName := "lemma_reuse", fileMap := default, maxHeartbeats := hb * 1000, initHeartbeats := ihb }
    let r ← try
        let (e, _) ← ((elabStmt.run' {}).run').toIO ctx { env := env }
        pure (some e)
      catch _ => pure none
    match r with
    | none => emit <| base.mergeObj (Json.mkObj [("event", "attempt"), ("outcome", "setup-failure"),
        ("why", "statement did not elaborate")])
    | some ty =>
      let scripts := (getArr c "scripts").filterMap (·.getStr?.toOption)
      for sc in scripts do
        let s ← runScript env [] ty "script" sc hb
        emit <| base.mergeObj (Json.mkObj [("event", "control-script"), ("script", sc),
          ("result", s.json)])
      runGoal env [] ty (condsOf c) rc hb budget maxLemmas offMod base

end LemmaReuse

unsafe def main : List String → IO Unit
  | ["census", m] => do
    initSearchPath (← findSysroot); enableInitializersExecution
    LemmaReuse.census m.toName
  | ["run", p] => do
    initSearchPath (← findSysroot); enableInitializersExecution
    LemmaReuse.runJob p
  | _ => IO.eprintln "usage: lean --run Runner.lean census <Module> | run <job.json>"
