/-
Evidence export for the evidence manifest (EC-16b, EC-16c). AuthorityEffect: None.

Run inside the Lean package whose theorems are cited, after `lake build`:

    lake env lean --run EvidenceExport.lean <Module> <Theorem> [<Theorem> ...]

It imports the compiled module and prints one JSON line: the module and, per
theorem, the statement text and the axioms the declaration depends on, sorted.

The statement text follows the method of the Codex digest table
(omega_codex `scripts/priced_observation_digests.py`): the output of
`#check @<Theorem>` with `pp.fullNames true`, from `lean` on a scratch file that
starts `import <Module>`, with every run of whitespace replaced by one space. So the SHA-256 the Rust gate
computes from it can be compared with the digest the Codex publishes. This
script computes no digest and decides nothing.

Exit 3: no such declaration. Exit 4: a declaration is not a theorem.
Exit 5: the `#check` run failed or its output could not be attributed.
-/
import Lean
open Lean Elab

/-- Collapse every run of whitespace to one space and trim the ends. -/
def normalize (s : String) : String :=
  let (words, last) := s.toList.foldl (fun (acc : List String × List Char) c =>
    if c.isWhitespace then
      (if acc.2.isEmpty then acc.1 else acc.1 ++ [String.ofList acc.2], [])
    else (acc.1, acc.2 ++ [c])) ([], [])
  " ".intercalate (if last.isEmpty then words else words ++ [String.ofList last])

/-- The output of `#check @t` per theorem, from a `lean` run on a scratch file that
imports `m`, exactly as the Codex digest script does it (a marker line before each
command, so each output chunk is attributed to its theorem). `lake env` supplies the
search path. -/
def checkMessages (m : String) (ts : List String) : IO (Except String (List String)) := do
  let mark := "@@DECL "
  let input := s!"import {m}\nset_option pp.fullNames true\n" ++ String.join (ts.map fun t =>
    s!"#eval IO.println \"{mark}{t}\"\n#check @{t}\n")
  let (h, path) ← IO.FS.createTempFile
  h.putStr input
  h.flush
  let out ← IO.Process.output { cmd := "lean", args := #[path.toString] }
  IO.FS.removeFile path
  if out.exitCode != 0 then
    return .error s!"CHECK_FAILED exit {out.exitCode}: {out.stdout}{out.stderr}"
  let mut chunks : Array (String × String) := #[]
  for line in out.stdout.splitOn "\n" do
    if line.startsWith mark then
      chunks := chunks.push ((line.drop mark.length).toString, "")
    else if h : chunks.size > 0 then
      let (name, body) := chunks[chunks.size - 1]
      chunks := chunks.set (chunks.size - 1) (name, body ++ line ++ "\n")
  if chunks.toList.map (·.1) != ts then
    return .error s!"CHECK_MESSAGES the lean output does not match the theorem list"
  return .ok (chunks.toList.map fun (_, body) => normalize body)

def main (args : List String) : IO UInt32 := do
  match args with
  | moduleName :: theorems@(_ :: _) =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{ module := moduleName.toName }] {} (trustLevel := 0)
    let mut rows := #[]
    for theoremName in theorems do
      let name := theoremName.toName
      match env.find? name with
      | none =>
        IO.eprintln s!"THEOREM_NOT_FOUND {theoremName}"
        return 3
      | some (.thmInfo _) =>
        let (axs, _) ← (collectAxioms name : CoreM (Array Name)).toIO
          { fileName := "<evidence>", fileMap := default } { env := env }
        rows := rows.push (theoremName, (axs.map toString).qsort (· < ·))
      | some _ =>
        IO.eprintln s!"NOT_A_THEOREM {theoremName}"
        return 4
    match ← checkMessages moduleName theorems with
    | .error e =>
      IO.eprintln e
      return 5
    | .ok statements =>
      let entries := (rows.toList.zip statements).map fun ((t, axioms), statement) =>
        Json.mkObj [("theorem", toJson t), ("statement", toJson statement), ("axioms", toJson axioms)]
      IO.println (Json.compress (Json.mkObj [
        ("module", toJson moduleName),
        ("theorems", Json.arr entries.toArray)]))
      return 0
  | _ =>
    IO.eprintln "usage: lean --run EvidenceExport.lean <Module> <Theorem> [<Theorem> ...]"
    return 2
