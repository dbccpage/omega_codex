import Lean

open Lean

namespace OmegaCodex.LeanMath

/-- Collect names from declaration syntax, without interpreting terms or tactics. -/
private partial def declarations (ctx : Parser.InputContext) (ns : Name)
    (command : Syntax) : Array Json := Id.run do
  if command.isOfKind ``Parser.Command.declaration then
    return (command.getArgs.filterMap fun decl => do
      let ident ← decl.getArgs.find? (·.isOfKind ``Parser.Command.declId)
      let name := ident[0].getId
      guard (!name.isAnonymous)
      let name := if (`_root_).isPrefixOf name then name.replacePrefix `_root_ .anonymous else ns ++ name
      let start := ctx.fileMap.toPosition (command.getPos?.getD 0)
      let stop := ctx.fileMap.toPosition (command.getTailPos?.getD 0)
      return Json.mkObj [
        ("name", toJson name.toString),
        ("kind", toJson (toString decl.getKind)),
        ("line", toJson start.line),
        ("end_line", toJson stop.line)])
  if command.isOfKind ``Parser.Command.mutual then
    return command[1].getArgs.flatMap (declarations ctx ns)
  if command.isOfKind ``Parser.Command.in then
    return declarations ctx ns command[2]
  return #[]

private def scan (env : Environment) (path : String) (parseCommands : Bool) : IO Json := do
  let source ← IO.FS.readFile path
  let ctx := Parser.mkInputContext source path
  let (header, initial, initialMessages) ← Parser.parseHeader ctx
  let imports := match header.raw with
    | `(Parser.Module.header| $[module]? $[prelude]? $imports*) =>
      imports.filterMap fun stx =>
        match stx with
        | `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod) => some mod.getId.toString
        | _ => none
    | _ => #[]
  let mut state := initial
  let mut messages := initialMessages
  let mut scopes : List Name := [.anonymous]
  let mut items := #[]
  while parseCommands do
    let ns := scopes.headD .anonymous
    let (cmd, next, log) := Parser.parseCommand ctx {env, options := {}, currNamespace := ns} state messages
    messages := log
    if Parser.isTerminalCommand cmd || next.pos == state.pos then break
    state := next
    if cmd.isOfKind ``Parser.Command.namespace then
      scopes := (ns ++ cmd[1].getId) :: scopes
    else if cmd.isOfKind ``Parser.Command.section then
      scopes := ns :: scopes
    else if cmd.isOfKind ``Parser.Command.end then
      scopes := scopes.drop 1
    items := items ++ declarations ctx ns cmd
  let errors := messages.toList.filter (·.severity == .error)
  let diagnostics ← (errors.take 5).mapM fun error => do
    return Json.mkObj [
      ("line", toJson error.pos.line),
      ("column", toJson error.pos.column),
      ("message", toJson (← error.data.toString))]
  return Json.mkObj [
    ("path", toJson path),
    ("imports", toJson imports),
    ("declarations", toJson items),
    ("stock_parser_errors", toJson errors.length),
    ("diagnostics", toJson diagnostics)]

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
  | _ => throw (IO.userError "expected no arguments or headers")
