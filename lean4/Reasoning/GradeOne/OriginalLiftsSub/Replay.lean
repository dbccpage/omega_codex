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

private def patchSource (patchDir tmp : FilePath) (patch : String) : IO Unit := do
  let path := tmp / patch
  IO.FS.writeFile path ((← IO.FS.readFile (patchDir / patch)).replace "\r\n" "\n")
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

private structure Profile where
  host : String
  modName : Name
  ns : Name
  packetDir : FilePath
  supportDir : FilePath
  archive : FilePath
  archiveBlob : String
  coreBlob : String
  proofPatch : String
  proofBlob : String
  roots : Nat
  -- The flag records whether the historical proof passes with just the core repair.
  rows : List (Nat × Nat × String × Bool)
  controlRows : Stage → List (String × Bool)

private def liftsProfile : Profile where
  host := "Lifts"
  modName := `tfqm.Imported.OperatorLifts.Lifts
  ns := `Reasoning.GradeOne.OriginalLiftsSub
  packetDir := packet
  supportDir := support
  archive := ("lean4" : FilePath) / lifts
  archiveBlob := "98898cc4d06e69a2275a6ee2235f801428c6ab53"
  coreBlob := "58a7dfecb077b4534818b704334b8a5fceb778c3"
  proofPatch := "lifts-proofs.patch"
  proofBlob := "ee74a7b805eddbe5e53747dd6dbf29829ac39ec6"
  roots := 14
  rows := [(4640, 24640, "guardrail_rejects_before_primary", true), (4643, 24643, "primary_decrease_accepts", true),
    (4644, 24644, "primary_increase_rejects", false), (4645, 24645, "secondary_increase_rejects", false)]
  controlRows := fun stage =>
    let core := stage != .stock
    [("Rat.normalize.reduced", core), ("Rat.sub", core), ("admits", core),
     ("not_lt_of_gt", stage == .repaired), ("Rat.mul", false),
     ("Reasoning.GradeOne.OriginalLiftsSub.subFieldsProp", core),
     ("Reasoning.GradeOne.OriginalLiftsSub.sub_fields", stage == .repaired)]

private def regulateProfile : Profile where
  host := "Regulate"
  modName := `Regulate
  ns := `Reasoning.GradeOne.OriginalRegulateMul
  packetDir := "dag/derivations/integration/original_regulate_mul"
  supportDir := "lean4/Reasoning/GradeOne/OriginalRegulateMul"
  archive := ("lean4/DerivationSources/integration/recovered_sources/papers_lean_recovery" : FilePath) /
    "018_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/lean4/Regulate.lean"
  archiveBlob := "0df1b376d534f8c30a0b0858fc38b93cc9252207"
  coreBlob := "4cf6895fb811803dc9837538e22a52911039efb4"
  proofPatch := "regulate-proofs.patch"
  proofBlob := "3c8a0ce472aa117139dbdb8d07498a4cba3a4bdf"
  roots := 17
  rows := [(4649, 24649, "collapsed_pair_passes", false), (4650, 24650, "deletion_shaped_passes", false),
    (4659, 24659, "ratio_infinite_rejects", false), (4660, 24660, "ratio_positive_admits", false),
    (4661, 24661, "ratio_positive_rejects", false), (4662, 24662, "tearing_after_descent", true)]
  controlRows := fun stage =>
    let core := stage != .stock
    [("Rat.mul", core), ("Rat.sub", core), ("ratioAdmits", core), ("passesGuards", core),
     ("Int.divExact_eq_tdiv", false), ("Reasoning.GradeOne.OriginalRegulateMul.mulFieldsProp", core),
     ("Reasoning.GradeOne.OriginalRegulateMul.mul_fields", core)]

private def Stage.label (stage : Stage) (host : String) : String := match stage with
  | .stock => s!"Stock Lean and historical {host}"
  | .coreOnly => s!"Repaired core and historical {host}"
  | .repaired => s!"Repaired core and {host} proofs"

private def checkOwners (profile : Profile) (worksheet : FilePath) (receipt : String) : IO Unit := do
  let rows := (← IO.FS.readFile worksheet).splitOn "\n" |>.map (fun row => row.trimAscii.toString.splitOn "\t")
  for (id, der, name, _) in profile.rows do
    let assigned := rows.filter fun fields => fields.head? == some s!"OWE-{id}"
    let [[_, owner, "original-host", path, label]] := assigned
      | throw <| IO.userError s!"missing, duplicate or malformed worksheet assignment for OWE-{id}"
    unless owner == s!"DER-{der}" && path == receipt && label == name do
      throw <| IO.userError s!"incorrect owner, receipt or declaration for OWE-{id}: {owner}, {path}, {label}"

private def expectedAudit (profile : Profile) (stage : Stage) : List String := Id.run do
  let core := stage != .stock
  let rows := profile.rows.flatMap fun (id, _, name, unchanged) =>
    [(s!"{profile.ns}.prop{id}", core), (name, stage == .repaired || (core && unchanged))]
  return (profile.controlRows stage ++ rows).map fun (name, clean) =>
    let deps := if clean then "[propext, Quot.sound]" else "[propext, Classical.choice, Quot.sound]"
    s!"'{name}' depends on axioms: {deps}"

-- Parse the whole JSON stream so a second diagnostic cannot hide behind the expected refusal.
private def onlyRefusal (result : IO.Process.Output) (reason : String) : Bool := Id.run do
  if result.exitCode != 1 || !result.stderr.trimAscii.isEmpty then return false
  let .ok msg := Json.parse result.stdout | return false
  return (msg.getObjValAs? String "severity").toOption == some "error" &&
    (msg.getObjValAs? String "data").toOption == some reason

private def audit (profile : Profile) (lean root tmp src : FilePath) (imports : Imports) (stage : Stage) : IO String := do
  let hostOut := tmp / "Host"
  let auditOut := tmp / "Audit"
  let auditName := profile.ns.str "Audit"
  discard <| successful (← compile lean tmp src profile.modName imports hostOut)
  let imports := imports.insert profile.modName (artifacts hostOut)
  let raw ← successful (← compile lean tmp (root / profile.supportDir / "Audit.lean") auditName imports auditOut)
  let lines := (raw.replace "\r\n" "\n").trimAscii.toString.splitOn "\n"
  unless lines == expectedAudit profile stage do
    throw <| IO.userError s!"unexpected axiom report at {stage.label profile.host}:\n{raw}"
  let report := s!"{stage.label profile.host}\n{String.intercalate "\n" lines}\n"
  let replay ← compile lean tmp (root / profile.supportDir / "KernelReplay.lean")
    (profile.ns.str "KernelReplay") (imports.insert auditName (artifacts auditOut))
    (json := stage != .repaired)
  if stage == .repaired then
    let msg := (← successful replay).trimAscii.toString
    unless msg.startsWith s!"kernel rechecked {profile.roots} roots from " do throw <| IO.userError msg
    return report ++ msg
  else
    let reason := "axiom outside the allowlist: Classical.choice"
    unless onlyRefusal replay reason do
      throw <| IO.userError s!"expected kernel replay to refuse: {replay.stdout}{replay.stderr}"
    return report ++ "Proof closure refused: " ++ reason

private def runProfile (profile : Profile) (root tmp lean : FilePath) (client : Option FilePath) : IO Unit := do
  let revision := (← successful (← process lean.toString #["--githash"])).trimAscii.toString
  unless revision == "d8b18978322de05a8f3dba51ef03cf5461676c17" do
    throw <| IO.userError s!"expected Lean v4.33.0, found {revision}"
  let sysroot : FilePath := (← successful (← process lean.toString #["--print-prefix"])).trimAscii.toString
  let coreSrc := sysroot / "src/lean"
  let archived := root / profile.archive
  let receipt := "dag/derivations/integration/agent3_grade_one_fixtures/OriginalRationalGates.json"
  checkOwners profile (root / "lean4/DerivationSources/integration/agent3_grade_one_fixtures/WORKSHEET.tsv") receipt
  checkBlob (coreSrc / basic) "9722e2373e6d49b7ec3e635a6125af895c9940b0"
  checkBlob (coreSrc / lemmas) "deed71ffd85ff032cc36811c1f33775fa8f6c139"
  checkBlob archived profile.archiveBlob
  checkBlob (root / receipt) "adcfffc599f4c57d87798e9dd0144438a89f27c5"
  let kernel := `Reasoning.GradeOne.NativeKernelReplay
  let kernelOut := tmp / "NativeKernelReplay"
  discard <| successful (← compile lean tmp (root / "lean4/Reasoning/GradeOne/NativeKernelReplay.lean")
    kernel {} kernelOut)
  let kernelImports : Imports := ({} : Imports).insert kernel (artifacts kernelOut)
  let stock ← audit profile lean root tmp archived kernelImports .stock

  copy (coreSrc / basic) (tmp / basic)
  patchSource (root / packet) tmp "rat-normalize.patch"
  if profile.modName == `Regulate then patchSource (root / profile.packetDir) tmp "rat-mul.patch"
  checkBlob (tmp / basic) profile.coreBlob
  let basicOut := tmp / "Basic"
  discard <| successful (← compile lean tmp (tmp / basic) `Init.Data.Rat.Basic {} basicOut true)
  for ext in ["ir", "ir.sig"] do
    unless (← IO.FS.readBinFile (basicOut.addExtension ext)) ==
        (← IO.FS.readBinFile ((sysroot / "lib/lean" / basic).withExtension ext)) do
      throw <| IO.userError s!"Rat.Basic executable artifact differs: {ext}"
  let imports := kernelImports.insert `Init.Data.Rat.Basic (artifacts basicOut true)
  let core ← audit profile lean root tmp archived imports .coreOnly

  let mut imports := imports
  if profile.modName == liftsProfile.modName then
    -- Re-elaborate just the rational lemmas required for the original Lifts order proof.
    let lemmasOut := tmp / "Lemmas"
    discard <| successful (← compile lean tmp (coreSrc / lemmas) `Init.Data.Rat.Lemmas imports lemmasOut true)
    imports := imports.insert `Init.Data.Rat.Lemmas (artifacts lemmasOut true)
    let orderOut := tmp / "Order"
    let orderName := `Reasoning.GradeOne.OriginalLiftsSub.Order
    discard <| successful (← compile lean tmp (root / support / "Order.lean") orderName imports orderOut)
    imports := imports.insert orderName (artifacts orderOut)
  let proofSrc := tmp / (if profile.modName == `Regulate then ("Regulate.lean" : FilePath) else lifts)
  copy archived proofSrc
  patchSource (root / profile.packetDir) tmp profile.proofPatch
  checkBlob proofSrc profile.proofBlob
  let repaired ← audit profile lean root tmp proofSrc imports .repaired
  let report := s!"Lean {revision}\n\n{stock}\n\n{core}\n\n{repaired}\n"
  let recorded ← IO.FS.readFile (root / profile.packetDir / "axioms.txt")
  unless report == recorded.replace "\r\n" "\n" do
    throw <| IO.userError s!"axioms.txt differs from the fresh replay:\n{report}"
  IO.print report
  if let some file := client then
    let clientImports := imports.insert profile.modName (artifacts (tmp / "Host"))
    IO.print (← successful (← compile lean tmp file `GateClient clientImports))

def run (root tmp lean : FilePath) (client : Option FilePath) : IO Unit :=
  runProfile liftsProfile root tmp lean client

def runRegulate (root tmp lean : FilePath) (client : Option FilePath) : IO Unit :=
  runProfile regulateProfile root tmp lean client

end LiftsReplay

def main (args : List String) : IO Unit := do
  let (run, args) := match args with
    | "--regulate" :: rest => (LiftsReplay.runRegulate, rest)
    | _ => (LiftsReplay.run, args)
  let client ← match args with
    | [] => pure none
    | [path] => some <$> IO.FS.realPath path
    | _ => throw <| IO.userError "usage: lean --run Replay.lean [--regulate] [client.lean]"
  let root ← IO.currentDir
  let lean ← IO.appPath
  IO.FS.withTempDir fun tmp => run root tmp lean client
