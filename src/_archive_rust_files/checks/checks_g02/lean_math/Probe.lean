-- Appended to the exporter driver only for a reviewed source blob.
open Lean Elab Command in
def probeDefinitions (moduleName : Name) : CommandElabM Unit := do
  let .ok input := Json.parse (← IO.FS.readFile "names.json") | throwError "invalid name list"
  let .ok names := fromJson? (α := Array String) input | throwError "expected source names"
  let env ← getEnv
  let results ← names.mapM fun sourceName => do
    let publicName := sourceName.toName
    let name := if env.contains publicName then publicName else mkPrivateNameCore moduleName publicName
    unless env.contains name do throwError "indexed definition missing from module: {sourceName}"
    try
      let _ ← liftTermElabM (OmegaCodex.LeanMath.exportDefinition name moduleName)
      return Json.null
    catch ex =>
      match ex with
      | .error _ msg => return toJson (← msg.toString)
      | _ => throw ex
  IO.println (toJson results).compress
