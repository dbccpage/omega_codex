import Lean

open Lean

namespace OmegaCodex.LeanMath

private def declarationId? (decl : Syntax) (index : Bool) : Option Name := do
  let args := if index && decl.isOfKind ``Parser.Command.instance then
    decl[3].getArgs -- the optional instance name, following its priority
  else decl.getArgs
  let id ← args.find? (·.isOfKind ``Parser.Command.declId)
  guard (id[0].isIdent && !id[0].getId.isAnonymous)
  return id[0].getId

private def diagnostic (ctx : Parser.InputContext) (cmd : Syntax) (msg : String) : Json :=
  let pos := ctx.fileMap.toPosition (cmd.getPos?.getD 0)
  Json.mkObj [("line", toJson pos.line), ("column", toJson pos.column), ("message", toJson msg)]

private structure CommandIndex where
  scopes : List (Name × Array String)
  rows : Array Json := #[]
  gaps : Array Json := #[]
  deriving Inhabited

/-- Collect source-level names; parsing does not execute the commands being indexed. -/
private partial def declarations (ctx : Parser.InputContext) (original : FileMap)
    (scopes : List (Name × Array String)) (command : Syntax) (index : Bool) : CommandIndex := Id.run do
  let (ns, sectionMods) := scopes.headD (.anonymous, #[])
  if command.isOfKind ``Parser.Command.mutual then
    let children := command[1].getArgs.map fun c => declarations ctx original scopes c index
    return { scopes, rows := children.flatMap (·.rows), gaps := children.flatMap (·.gaps) }
  if command.isOfKind ``Parser.Command.in then
    if !index then
      let body := declarations ctx original scopes command[2] false
      return { body with scopes := scopes }
    -- Lean expands this to an unnamed section enclosing both commands and a final end.
    let leftStep := declarations ctx original ((ns, sectionMods) :: scopes) command[0] true
    let body := declarations ctx original leftStep.scopes command[2] true
    return { scopes := body.scopes.drop 1, rows := leftStep.rows ++ body.rows, gaps := leftStep.gaps ++ body.gaps }
  if command.isOfKind ``Parser.Command.namespace then
    let name := command[1].getId
    let mut entered := scopes
    for part in (if index then name.components else [name]) do
      let parent := (entered.headD (.anonymous, #[])).1
      entered := (parent ++ part, sectionMods) :: entered
    return { scopes := entered }
  if command.isOfKind ``Parser.Command.section then
    let flags := command[0].getArgs.flatMap fun opt => opt.getArgs.filterMap fun flag =>
      if flag.isAtom && #["public", "noncomputable", "meta", "expose"].contains flag.getAtomVal then
        some flag.getAtomVal else none
    let depth := if index then max 1 command[2][0].getId.getNumParts else 1
    return { scopes := List.replicate depth (ns, sectionMods ++ flags) ++ scopes }
  if command.isOfKind ``Parser.Command.end then
    let depth := match command with
      | `(end $[$name $[.%$_$_]?]?) => name.map (·.getId.getNumParts) |>.getD 1
      | _ => 1
    return { scopes := scopes.drop (if index then depth else 1) }
  if command.isOfKind ``Parser.Command.declaration then
    let decl := command[1]
    if let some name := declarationId? decl index then
      let name := if (`_root_).isPrefixOf name then name.replacePrefix `_root_ .anonymous else ns ++ name
      let start := ctx.fileMap.toPosition (command.getPos?.getD 0)
      let stop := ctx.fileMap.toPosition (command.getTailPos?.getD 0)
      let mut fields := [("name", toJson name.toString), ("kind", toJson decl.getKind.toString),
        ("line", toJson start.line), ("end_line", toJson stop.line)]
      if index then
        -- Map parser positions back to the original Git bytes, including both bytes of CRLF.
        let modifiers := command[0].getArgs.extract 2 command[0].getNumArgs
        let mut flags := modifiers.flatMap fun opt => opt.getArgs.map fun m => m[0].getAtomVal
        if decl.isOfKind ``Parser.Command.instance then
          flags := flags ++ (decl[0][0].getArgs.map fun attr => attr[0].getAtomVal)
        fields := fields ++ [("start_byte", toJson (original.ofPosition start).byteIdx),
          ("end_byte", toJson (original.ofPosition stop).byteIdx), ("modifiers", toJson flags),
          ("section_modifiers", toJson sectionMods)]
      return { scopes, rows := #[Json.mkObj fields] }
    if decl.isOfKind ``Parser.Command.example then return { scopes }
  -- Other commands may introduce names through elaboration or custom syntax.
  if index && !#[``Parser.Command.open, ``Parser.Command.variable, ``Parser.Command.universe,
      ``Parser.Command.check, ``Parser.Command.print, ``Parser.Command.printAxioms,
      ``Parser.Command.set_option, ``Parser.Command.moduleDoc].contains command.getKind then
    return { scopes, gaps := #[diagnostic ctx command s!"unindexed command: {command.getKind}"] }
  return { scopes }

private def scan (env : Environment) (path : String) (parseCommands : Bool) (index := false) : IO Json := do
  let source ← IO.FS.readFile path
  let original := FileMap.ofString source
  let ctx := Parser.mkInputContext source path
  let (header, initial, initialMessages) ← Parser.parseHeader ctx
  let (imports, implicitInit) := match header.raw with
    | `(Parser.Module.header| $[module]? $[$pre:prelude]? $imports*) =>
      (imports.filterMap fun stx =>
        match stx with
        | `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod) => some mod.getId.toString
        | _ => none, pre.isNone)
    | _ => (#[], false)
  let mut state := initial
  let mut messages := initialMessages
  let mut scopes : List (Name × Array String) := []
  let mut items := #[]
  let mut gaps := #[]
  while parseCommands do
    let ns := (scopes.headD (.anonymous, #[])).1
    let (cmd, next, log) := Parser.parseCommand ctx {env, options := {}, currNamespace := ns} state messages
    messages := log
    if Parser.isTerminalCommand cmd then
      if index && !cmd.isOfKind ``Parser.Command.eoi then
        gaps := gaps.push (diagnostic ctx cmd s!"parser stopped at {cmd.getKind}")
      break
    if next.pos == state.pos then
      gaps := gaps.push (diagnostic ctx cmd "parser stopped before end of input")
      break
    state := next
    let step := declarations ctx original scopes cmd index
    scopes := step.scopes
    items := items ++ step.rows
    gaps := gaps ++ step.gaps
  let errors := messages.toList.filter (·.severity == .error)
  let diagnostics ← (errors.take 5).mapM fun error => do
    return Json.mkObj [
      ("line", toJson error.pos.line),
      ("column", toJson error.pos.column),
      ("message", toJson (← error.data.toString))]
  let mut fields := [("path", toJson path), ("imports", toJson imports),
    ("declarations", toJson items), ("stock_parser_errors", toJson errors.length),
    ("diagnostics", toJson diagnostics)]
  if index then
    fields := fields ++ [("implicit_init", toJson implicitInit), ("unindexed", toJson gaps)]
  return Json.mkObj fields

unsafe def scanStdin (parseCommands : Bool) (index := false) : IO Unit := do
  -- Only stock syntax is loaded. Recovered syntax and imported extensions require review.
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{module := `Lean}] {}
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.str path) := Json.parse line | throw (IO.userError "expected a JSON source path")
    let record ← try scan env path parseCommands index catch error =>
      pure (Json.mkObj [("path", toJson path), ("read_error", toJson error.toString)])
    stdout.putStrLn record.compress
    stdout.flush

end OmegaCodex.LeanMath

unsafe def main (args : List String) : IO Unit :=
  match args with
  | [] => OmegaCodex.LeanMath.scanStdin true
  | ["index-stdin"] => do
    Lean.initSearchPath (← Lean.findSysroot)
    OmegaCodex.LeanMath.scanStdin true true
  | ["headers"] => OmegaCodex.LeanMath.scanStdin false
  | ["index", path] => do
    Lean.enableInitializersExecution
    let env ← Lean.importModules (loadExts := true) #[{module := `Lean}] {}
    IO.println (← OmegaCodex.LeanMath.scan env path true true).compress
  | _ => throw (IO.userError "expected no arguments, headers, index-stdin, or index FILE")
