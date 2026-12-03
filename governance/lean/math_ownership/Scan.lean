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

/-- Collect source-level names; parsing does not execute the commands being indexed. -/
private partial def declarations (ctx : Parser.InputContext) (original : FileMap) (ns : Name)
    (command : Syntax) (index : Bool) (sectionMods : Array String)
    : Array Json × Array Json := Id.run do
  if command.isOfKind ``Parser.Command.mutual then
    let children := command[1].getArgs.map fun c => declarations ctx original ns c index sectionMods
    return (children.flatMap Prod.fst, children.flatMap Prod.snd)
  if command.isOfKind ``Parser.Command.in then
    return declarations ctx original ns command[2] index sectionMods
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
      return (#[Json.mkObj fields], #[])
    if decl.isOfKind ``Parser.Command.example then return (#[], #[])
  -- Other commands may introduce names through elaboration or custom syntax.
  if index && !#[``Parser.Command.namespace, ``Parser.Command.section, ``Parser.Command.end,
      ``Parser.Command.open, ``Parser.Command.variable, ``Parser.Command.universe,
      ``Parser.Command.check, ``Parser.Command.print, ``Parser.Command.printAxioms,
      ``Parser.Command.set_option, ``Parser.Command.moduleDoc].contains command.getKind then
    return (#[], #[diagnostic ctx command s!"unindexed command: {command.getKind}"])
  return (#[], #[])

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
    let (ns, mods) := scopes.headD (.anonymous, #[])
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
    if cmd.isOfKind ``Parser.Command.namespace then
      let name := cmd[1].getId
      for part in (if index then name.components else [name]) do
        let parent := (scopes.headD (.anonymous, #[])).1
        scopes := (parent ++ part, mods) :: scopes
    else if cmd.isOfKind ``Parser.Command.section then
      let flags := cmd[0].getArgs.flatMap fun opt => opt.getArgs.filterMap fun flag =>
        if flag.isAtom && #["public", "noncomputable", "meta", "expose"].contains flag.getAtomVal then
          some flag.getAtomVal else none
      let depth := if index then max 1 cmd[2][0].getId.getNumParts else 1
      scopes := List.replicate depth (ns, mods ++ flags) ++ scopes
    else if cmd.isOfKind ``Parser.Command.end then
      let depth := match cmd with
        | `(end $[$name $[.%$_$_]?]?) => name.map (·.getId.getNumParts) |>.getD 1
        | _ => 1
      scopes := scopes.drop (if index then depth else 1)
    let (rows, missing) := declarations ctx original ns cmd index mods
    items := items ++ rows
    gaps := gaps ++ missing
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

unsafe def scanStdin (parseCommands : Bool) : IO Unit := do
  -- Only stock syntax is loaded. Recovered syntax and imported extensions require review.
  enableInitializersExecution
  let env ← importModules (loadExts := true) #[{module := `Lean}] {}
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.str path) := Json.parse line | throw (IO.userError "expected a JSON source path")
    let record ← try scan env path parseCommands catch error =>
      pure (Json.mkObj [("path", toJson path), ("read_error", toJson error.toString)])
    stdout.putStrLn record.compress

end OmegaCodex.LeanMath

unsafe def main (args : List String) : IO Unit :=
  match args with
  | [] => OmegaCodex.LeanMath.scanStdin true
  | ["headers"] => OmegaCodex.LeanMath.scanStdin false
  | ["index", path] => do
    Lean.enableInitializersExecution
    let env ← Lean.importModules (loadExts := true) #[{module := `Lean}] {}
    IO.println (← OmegaCodex.LeanMath.scan env path true true).compress
  | _ => throw (IO.userError "expected no arguments, headers, or index FILE")
