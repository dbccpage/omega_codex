import Lean.Setup

open System Lean

namespace LiftsReplay

private def packet : FilePath := "dag/derivations/integration/original_lifts_sub"
private def support : FilePath := "lean4/Reasoning/GradeOne/OriginalLiftsSub"
private def lifts : FilePath := "tfqm/Imported/OperatorLifts/Lifts.lean"
private def basic : FilePath := "Init/Data/Rat/Basic.lean"
private def lemmas : FilePath := "Init/Data/Rat/Lemmas.lean"

private def process (cmd : String) (args : Array String) (cwd : Option FilePath := none) :=
  IO.Process.output { cmd, args, cwd, env := #[("LEAN_PATH", none), ("LEAN_SRC_PATH", none)] }

private def successful (result : IO.Process.Output) : IO String := do
  if result.exitCode != 0 then throw <| IO.userError (result.stdout ++ result.stderr)
  return result.stdout

private def checkBlob (path : FilePath) (expected : String) : IO Unit := do
  let actual ← successful (← process "git" #["hash-object", "--no-filters", path.toString])
  unless actual.trimAscii == expected do
    throw <| IO.userError s!"unexpected Git blob for {path}: {actual}"

private def copy (src dst : FilePath) : IO Unit := do
  IO.FS.createDirAll dst.parent.get!
  IO.FS.writeBinFile dst (← IO.FS.readBinFile src)

private def patchSource (root tmp : FilePath) (patch : String) : IO Unit := do
  let path := tmp / patch
  IO.FS.writeFile path ((← IO.FS.readFile (root / packet / patch)).replace "\r\n" "\n")
  discard <| successful (← process "git"
    #["-c", "core.autocrlf=false", "apply", "--no-index", "--whitespace=error", "--unidiff-zero",
      path.toString] tmp)

private abbrev Imports := NameMap ImportArtifacts

private def artifacts (stem : FilePath) (partitioned : Bool := false) : ImportArtifacts :=
  if partitioned then
    ⟨#[#[stem.addExtension "olean", stem.addExtension "olean.server", stem.addExtension "olean.private"],
        #[stem.addExtension "ir.sig", stem.addExtension "ir"]]⟩
  else ⟨#[#[stem.addExtension "olean"]]⟩

private def compile (lean tmp src : FilePath) (name : Name) (imports : Imports)
    (out : Option FilePath := none) (isModule := false) (json := false) : IO IO.Process.Output := do
  let setup := tmp / "module.setup.json"
  IO.FS.writeFile setup (toJson ({ name, isModule, importArts := imports } : ModuleSetup)).compress
  let args := if json then #["--json", s!"--setup={setup}"] else #[s!"--setup={setup}"]
  let args := args ++ (out.map (fun p => #["-o", (p.addExtension "olean").toString])).getD #[]
  return ← process lean.toString (args.push src.toString) src.parent

private inductive Stage where | stock | coreOnly | repaired
  deriving BEq

private def Stage.label : Stage → String
  | .stock => "Stock Lean and historical Lifts"
  | .coreOnly => "Repaired core and historical Lifts"
  | .repaired => "Repaired core and Lifts proofs"

private def targets := [(4640, "guardrail_rejects_before_primary"), (4643, "primary_decrease_accepts"),
  (4644, "primary_increase_rejects"), (4645, "secondary_increase_rejects")]

private def checkOwners (worksheet : FilePath) (receipt : String) : IO Unit := do
  let rows := (← IO.FS.readFile worksheet).splitOn "\n" |>.map (fun row => row.trimAscii.toString.splitOn "\t")
  for (id, name) in targets do
    let assigned := rows.filter fun fields => fields.head? == some s!"OWE-{id}"
    let [[_, _, "original-host", path, label]] := assigned
      | throw <| IO.userError s!"missing, duplicate or malformed worksheet assignment for OWE-{id}"
    unless path == receipt && label == name do
      throw <| IO.userError s!"incorrect receipt or declaration for OWE-{id}: {path}, {label}"

private def expectedAudit (stage : Stage) : List String := Id.run do
  let core := stage != .stock
  let fixed := stage == .repaired
  let line := fun (name : String) (clean : Bool) =>
    let deps := if clean then "[propext, Quot.sound]" else "[propext, Classical.choice, Quot.sound]"
    s!"'{name}' depends on axioms: {deps}"
  let coreRows := [line "Rat.normalize.reduced" core, line "Rat.sub" core, line "admits" core,
    line "not_lt_of_gt" fixed, line "Rat.mul" false,
    line "Reasoning.GradeOne.OriginalLiftsSub.subFieldsProp" core,
    line "Reasoning.GradeOne.OriginalLiftsSub.sub_fields" fixed]
  return coreRows ++ targets.flatMap fun (id, name) =>
    let unchangedProof := id == 4640 || id == 4643
    [line s!"Reasoning.GradeOne.OriginalLiftsSub.prop{id}" core, line name (fixed || (core && unchangedProof))]

-- Parse the whole JSON stream so a second diagnostic cannot hide behind the expected refusal.
private def onlyRefusal (result : IO.Process.Output) (reason : String) : Bool := Id.run do
  if result.exitCode != 1 || !result.stderr.trimAscii.isEmpty then return false
  let .ok msg := Json.parse result.stdout | return false
  return (msg.getObjValAs? String "severity").toOption == some "error" &&
    (msg.getObjValAs? String "data").toOption == some reason

private def audit (lean root tmp src : FilePath) (imports : Imports) (stage : Stage) : IO String := do
  let liftsOut := tmp / "Lifts"
  let auditOut := tmp / "Audit"
  let liftsName := `tfqm.Imported.OperatorLifts.Lifts
  let auditName := `Reasoning.GradeOne.OriginalLiftsSub.Audit
  discard <| successful (← compile lean tmp src liftsName imports liftsOut)
  let imports := imports.insert liftsName (artifacts liftsOut)
  let raw ← successful (← compile lean tmp (root / support / "Audit.lean") auditName imports auditOut)
  let lines := (raw.replace "\r\n" "\n").trimAscii.toString.splitOn "\n"
  unless lines == expectedAudit stage do
    throw <| IO.userError s!"unexpected axiom report at {stage.label}:\n{raw}"
  let report := s!"{stage.label}\n{String.intercalate "\n" lines}\n"
  let replay ← compile lean tmp (root / support / "KernelReplay.lean")
    `Reasoning.GradeOne.OriginalLiftsSub.KernelReplay (imports.insert auditName (artifacts auditOut))
    (json := stage != .repaired)
  if stage == .repaired then
    let msg := (← successful replay).trimAscii.toString
    unless msg.startsWith "kernel rechecked 14 roots from " do throw <| IO.userError msg
    return report ++ msg
  else
    let reason := "axiom outside the allowlist: Classical.choice"
    unless onlyRefusal replay reason do
      throw <| IO.userError s!"expected kernel replay to refuse: {replay.stdout}{replay.stderr}"
    return report ++ "Proof closure refused: " ++ reason

def run (root tmp lean : FilePath) (client : Option FilePath) : IO Unit := do
  let revision := (← successful (← process lean.toString #["--githash"])).trimAscii.toString
  unless revision == "d8b18978322de05a8f3dba51ef03cf5461676c17" do
    throw <| IO.userError s!"expected Lean v4.33.0, found {revision}"
  let sysroot : FilePath := (← successful (← process lean.toString #["--print-prefix"])).trimAscii.toString
  let coreSrc := sysroot / "src/lean"
  let archived := root / "lean4" / lifts
  let receipt := "dag/derivations/integration/agent3_grade_one_fixtures/OriginalRationalGates.json"
  checkOwners (root / "lean4/DerivationSources/integration/agent3_grade_one_fixtures/WORKSHEET.tsv") receipt
  checkBlob (coreSrc / basic) "9722e2373e6d49b7ec3e635a6125af895c9940b0"
  checkBlob (coreSrc / lemmas) "deed71ffd85ff032cc36811c1f33775fa8f6c139"
  checkBlob archived "98898cc4d06e69a2275a6ee2235f801428c6ab53"
  checkBlob (root / receipt) "adcfffc599f4c57d87798e9dd0144438a89f27c5"
  let stock ← audit lean root tmp archived {} .stock

  copy (coreSrc / basic) (tmp / basic)
  patchSource root tmp "rat-normalize.patch"
  checkBlob (tmp / basic) "58a7dfecb077b4534818b704334b8a5fceb778c3"
  let basicOut := tmp / "Basic"
  discard <| successful (← compile lean tmp (tmp / basic) `Init.Data.Rat.Basic {} basicOut true)
  for ext in ["ir", "ir.sig"] do
    unless (← IO.FS.readBinFile (basicOut.addExtension ext)) ==
        (← IO.FS.readBinFile ((sysroot / "lib/lean" / basic).withExtension ext)) do
      throw <| IO.userError s!"Rat.Basic executable artifact differs: {ext}"
  let imports : Imports := ({} : Imports).insert `Init.Data.Rat.Basic (artifacts basicOut true)
  let core ← audit lean root tmp archived imports .coreOnly

  -- Re-elaborate the rational order lemmas against the new normalization proof.
  let lemmasOut := tmp / "Lemmas"
  discard <| successful (← compile lean tmp (coreSrc / lemmas) `Init.Data.Rat.Lemmas imports lemmasOut true)
  let imports := imports.insert `Init.Data.Rat.Lemmas (artifacts lemmasOut true)
  let orderOut := tmp / "Order"
  let orderName := `Reasoning.GradeOne.OriginalLiftsSub.Order
  discard <| successful (← compile lean tmp (root / support / "Order.lean") orderName imports orderOut)
  copy archived (tmp / lifts)
  patchSource root tmp "lifts-proofs.patch"
  checkBlob (tmp / lifts) "ee74a7b805eddbe5e53747dd6dbf29829ac39ec6"
  let imports := imports.insert orderName (artifacts orderOut)
  let repaired ← audit lean root tmp (tmp / lifts) imports .repaired
  let report := s!"Lean {revision}\n\n{stock}\n\n{core}\n\n{repaired}\n"
  let recorded ← IO.FS.readFile (root / packet / "axioms.txt")
  unless report == recorded.replace "\r\n" "\n" do
    throw <| IO.userError s!"axioms.txt differs from the fresh replay:\n{report}"
  IO.print report
  if let some file := client then
    let imports := imports.insert `tfqm.Imported.OperatorLifts.Lifts (artifacts (tmp / "Lifts"))
    IO.print (← successful (← compile lean tmp file `LiftsClient imports))

end LiftsReplay

def main (args : List String) : IO Unit := do
  let client ← match args with
    | [] => pure none
    | [path] => some <$> IO.FS.realPath path
    | _ => throw <| IO.userError "usage: lean --run Replay.lean [client.lean]"
  let root ← IO.currentDir
  let lean ← IO.appPath
  IO.FS.withTempDir fun tmp => LiftsReplay.run root tmp lean client
