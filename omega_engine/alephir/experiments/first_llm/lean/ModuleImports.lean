import Lean
/-! Print one JSON line per module: its direct imports, read from the stored `.olean`.
  lean --run ModuleImports.lean <ModuleListFile>      (one module name per line)
AuthorityEffect: None. Reads headers only; loads no environment. -/
open Lean

unsafe def main : List String → IO Unit
  | [listFile] => do
    initSearchPath (← findSysroot)
    for line in (← IO.FS.lines listFile) do
      let m := line.trimAscii.toString
      if m.isEmpty then continue
      try
        let f ← findOLean m.toName
        let (d, _) ← readModuleData f
        let imps := d.imports.map (fun i => toJson i.module.toString)
        IO.println (Json.compress (Json.mkObj [("module", toJson m), ("imports", Json.arr imps), ("olean", toJson f.toString)]))
      catch e =>
        IO.println (Json.compress (Json.mkObj [("module", toJson m), ("error", toJson (toString e))]))
  | _ => IO.eprintln "usage: lean --run ModuleImports.lean <module-list-file>"
