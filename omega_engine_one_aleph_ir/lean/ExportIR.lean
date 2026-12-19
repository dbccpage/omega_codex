import Lean
open Lean
/- Extended typed-IR exporter (MUSE-IR-001 slice 2). Extends pilot Export.lean.
   Trusted, same-version .olean shards only; bounded args.
   Usage: lean --run ExportIR.lean [--include-proofs] [--include-internal]
          [--max N] [--module NAME] file.olean ...
   Env-query mode (MUSE-IR-003 slice A, elaborated-proposition contract):
          lean --run ExportIR.lean --env-query --module Checked
               --decl AlephIRCheck.check0 --decl Synth.P ...
   imports the named module (found via LEAN_PATH; LEAN_SYSROOT or a `lean`
   on PATH locates the toolchain) and emits one JSON object per requested
   declaration: {"requested_name":..., "found":bool, "record":<record|null>}
   where <record> is exactly the per-declaration record of the .olean mode
   (same typed-IR tree encoding), so a verification theorem's elaborated
   type and the candidate declarations' types/telescopes can be validated
   on elaborated Expr trees rather than surface syntax.  A missing or
   undecodable name yields found=false, never a guessed record.
   One JSON object per declaration (JSONL) on stdout. A receipt JSON
   object is written to stderr. Normalized trees erase binder
   names/metadata and number universe params (pilot-compatible encoding);
   binder names+kinds are retained in separate type_binders/body_binders.
   Toolchain label: checked under Lean 4.35.0 (toolchain-upgraded vs the
   pilot's pinned 4.33.0); do not mix .olean versions. -/
namespace ExportIR

def nm : Name → Json
  | .anonymous => .null
  | .str p s => .arr #[nm p, toJson s]
  | .num p i => .arr #[nm p, toJson i]

def tag (s : String) (a : Array Json := #[]) := Json.arr (#[toJson s] ++ a)

def level (us : List Name) : Level → Json
  | .zero => tag "0"
  | .succ l => tag "s" #[level us l]
  | .max l r => tag "max" #[level us l, level us r]
  | .imax l r => tag "imax" #[level us l, level us r]
  | .param n => if us.contains n then tag "u" #[toJson (us.idxOf n)] else tag "param" #[nm n]
  | .mvar _ => tag "invalid"

def bi : BinderInfo → Json
  | .default => toJson 0
  | .implicit => toJson 1
  | .strictImplicit => toJson 2
  | .instImplicit => toJson 3

def tree (us : List Name) : Expr → Json
  | .bvar i => tag "v" #[toJson i]
  | .fvar id => tag "fvar" #[toJson id.name.toString]
  | .mvar _ => tag "mvar"
  | .sort l => tag "sort" #[level us l]
  | .const n ls => tag "c" #[nm n, .arr (ls.map (level us)).toArray]
  | .app f x => tag "@" #[tree us f, tree us x]
  | .lam _ d b k => tag "lam" #[bi k, tree us d, tree us b]
  | .forallE _ d b k => tag "pi" #[bi k, tree us d, tree us b]
  | .letE _ d v b nd => tag "let" #[toJson nd, tree us d, tree us v, tree us b]
  | .lit (.natVal i) => tag "nat" #[toJson i]
  | .lit (.strVal s) => tag "str" #[toJson s]
  | .proj n i v => tag "proj" #[nm n, toJson i, tree us v]
  | .mdata _ e => tree us e

/-- Binder [name, kind] pairs in traversal order (separate from tree). -/
partial def binders : Expr → Array Json
  | .lam n d b k => #[Json.arr #[toJson n.toString, bi k]] ++ binders d ++ binders b
  | .forallE n d b k => #[Json.arr #[toJson n.toString, bi k]] ++ binders d ++ binders b
  | .letE n d v b _ => #[Json.arr #[toJson n.toString, toJson 0]] ++ binders d ++ binders v ++ binders b
  | .app f x => binders f ++ binders x
  | .proj _ _ v => binders v
  | .mdata _ e => binders e
  | _ => #[]

/-- Direct constant dependencies, sorted unique. -/
partial def deps : Expr → List Name
  | .const n _ => [n]
  | .app f x => deps f ++ deps x
  | .lam _ d b _ => deps d ++ deps b
  | .forallE _ d b _ => deps d ++ deps b
  | .letE _ d v b _ => deps d ++ deps v ++ deps b
  | .proj n _ v => n :: deps v
  | .mdata _ e => deps e
  | _ => []

def depsJson (e : Expr) : Json :=
  let ns := (deps e).eraseDups
  let sorted := ns.toArray.qsort (fun a b => a.toString < b.toString)
  .arr (sorted.map fun n => toJson n.toString)

def quotKind : QuotKind → String
  | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"

structure Opts where
  includeProofs : Bool := false
  includeInternal : Bool := false
  maxDecls : Nat := 100000
  maxBodyNodes : Nat := 0
  moduleOverride : Option String := none
  envQuery : Bool := false
  decls : List String := []

/-- Count expression AST nodes up to `limit + 1` (short-circuiting once limit is exceeded). -/
partial def exprNodeCountBounded (e : Expr) (limit : Nat) : Nat :=
  let rec go (fuel : Nat) (cur : Expr) (acc : Nat) : Nat :=
    if acc > limit || fuel == 0 then acc
    else
      let f := fuel - 1
      match cur with
      | .app fn arg => go f arg (go f fn (acc + 1))
      | .lam _ d b _ => go f b (go f d (acc + 1))
      | .forallE _ d b _ => go f b (go f d (acc + 1))
      | .letE _ d v b _ => go f b (go f v (go f d (acc + 1)))
      | .proj _ _ v => go f v (acc + 1)
      | .mdata _ inner => go f inner acc
      | _ => acc + 1
  go (limit * 4 + 64) e 0

/-- Merge a key-value pair into a JSON object. -/
def jsonObjMerge (base : Json) (k : String) (v : Json) : Json :=
  match base with
  | .obj kv => .obj (kv.insert k v)
  | other => other

def moduleOf (file : String) (o : Opts) : String :=
  match o.moduleOverride with
  | some m => m
  | none =>
    let base := (file.splitOn "/").getLast?.getD file
    if base.endsWith ".olean" then String.ofList (base.toList.take (base.length - 6)) else base

def record (o : Opts) (file : String) (ci : ConstantInfo) (modulePrivateChecked : Bool := false) : Option Json := do
  let us := ci.levelParams
  let (kind, body, mutExtra) : String × Option Expr × Json ← match ci with
    | .defnInfo d => pure ("def", some d.value, Json.mkObj [
        ("safety", toJson (match d.safety with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial")), ("all", .arr (d.all.map fun n => toJson n.toString).toArray)])
    | .thmInfo d => pure ("theorem", if o.includeProofs then some d.value else none, Json.mkObj [])
    | .axiomInfo d => pure ("axiom", none, Json.mkObj [("is_unsafe", toJson d.isUnsafe)])
    | .opaqueInfo d => pure ("opaque", some d.value, Json.mkObj [("is_unsafe", toJson d.isUnsafe)])
    | .inductInfo d => pure ("inductive", none, Json.mkObj [
        ("num_params", toJson d.numParams), ("num_indices", toJson d.numIndices),
        ("all", .arr (d.all.map fun n => toJson n.toString).toArray),
        ("ctors", .arr (d.ctors.map fun n => toJson n.toString).toArray),
        ("is_rec", toJson d.isRec), ("is_unsafe", toJson d.isUnsafe)])
    | .ctorInfo d => pure ("ctor", none, Json.mkObj [
        ("induct", toJson d.induct.toString), ("cidx", toJson d.cidx),
        ("num_params", toJson d.numParams), ("num_fields", toJson d.numFields)])
    | .recInfo d => pure ("recursor", none, Json.mkObj [
        ("all", .arr (d.all.map fun n => toJson n.toString).toArray),
        ("num_params", toJson d.numParams), ("num_indices", toJson d.numIndices),
        ("num_motives", toJson d.numMotives), ("num_minors", toJson d.numMinors),
        ("k", toJson d.k),
        ("rules", .arr (d.rules.map fun r => Json.mkObj [
          ("ctor", toJson r.ctor.toString), ("nfields", toJson r.nfields),
          ("rhs", tree us r.rhs)]).toArray)])
    | .quotInfo d => pure ("quot", none, Json.mkObj [("quot_kind", toJson (quotKind d.kind))])
  let (body, extra) :=
    if o.maxBodyNodes > 0 then
      match body with
      | some b =>
        if exprNodeCountBounded b o.maxBodyNodes > o.maxBodyNodes then
          (none, jsonObjMerge mutExtra "body_omitted_reason" (toJson "body-node-budget"))
        else
          (some b, mutExtra)
      | none => (none, mutExtra)
    else (body, mutExtra)
  let extra := jsonObjMerge extra "module_private_checked" (toJson modulePrivateChecked)
  pure <| Json.mkObj [
    ("schema_version", toJson 1),
    ("module", toJson (moduleOf file o)),
    ("source_file", toJson file),
    ("name", toJson ci.name.toString),
    ("kind", toJson kind),
    ("level_params", .arr (us.map fun n => toJson n.toString).toArray),
    ("type_tree", tree us ci.type),
    ("body_tree", match body with | some b => tree us b | none => Json.null),
    ("type_binders", .arr (binders ci.type)),
    ("body_binders", .arr (match body with | some b => binders b | none => #[])),
    ("deps_type", depsJson ci.type),
    ("deps_body", match body with | some b => depsJson b | none => Json.arr #[]),
    ("extra", extra)]

def fnv1a64 (bytes : ByteArray) : UInt64 := Id.run do
  let mut hash : UInt64 := 0xCBF29CE484222325
  let mut index : Nat := 0
  while index < bytes.size do
    let byte := bytes.get! index
    hash := hash ^^^ byte.toUInt64
    hash := hash * 0x100000001B3
    index := index + 1
  return hash

def hex64 (value : UInt64) : String :=
  let digits := Nat.toDigits 16 value.toNat
  let raw := String.ofList digits
  if raw.length ≥ 16 then raw
  else String.ofList (List.replicate (16 - raw.length) '0') ++ raw

/-- FNV-1a 64 of the requested file, or null when those bytes cannot be read.
    This is not SHA-256. A module name that is not a file stays unavailable. -/
def artifactDigestFields (requested : String) : IO (Json × Json) := do
  try
    let bytes ← IO.FS.readBinFile requested
    return (toJson (hex64 (fnv1a64 bytes)), toJson "fnv-1a-64")
  catch _ =>
    return (Json.null, toJson "unavailable")

def emitReceipt (o : Opts) (requested : String) (emitted filtered : Nat)
    (truncated : Bool) (outcome : String) (moduleComplete : Bool) : IO Unit := do
  let moduleField :=
    if moduleComplete then
      match o.moduleOverride with
      | some m => toJson m
      | none => Json.null
    else
      Json.null
  let omittedKnown := !truncated
  let omittedField := if omittedKnown then toJson filtered else Json.null
  let proofIncluded := o.includeProofs
  let (digestField, digestAlg) ← artifactDigestFields requested
  let receipt := Json.mkObj [
    ("schema", toJson "aleph_ir.export_receipt/v1"),
    ("kind", toJson "export_receipt"),
    ("requested_artifact", toJson requested),
    ("artifact_digest", digestField),
    ("artifact_digest_alg", digestAlg),
    ("compiler_identity", toJson Lean.versionString),
    ("module_identity", moduleField),
    ("module_identity_complete", toJson moduleComplete),
    ("records_emitted", toJson emitted),
    ("records_omitted", omittedField),
    ("records_omitted_known", toJson omittedKnown),
    ("filtering_policy", toJson (if o.includeInternal then "all-constants" else "skip-internal-and-private")),
    ("truncation", toJson truncated),
    ("proof_body_policy", toJson (if proofIncluded then "included" else "omitted")),
    ("theorem_body_is_extracted_proof", toJson proofIncluded),
    ("omitted_theorem_body_is_extracted_proof", toJson false),
    ("process_outcome", toJson outcome)]
  IO.eprintln receipt.compress

def scan (o : Opts) (file : String) : IO (Nat × Nat × Bool) := do
  let basePath := System.FilePath.mk file
  let serverPath := System.FilePath.mk (file ++ ".server")
  let privPath := System.FilePath.mk (file ++ ".private")
  let hasServer ← serverPath.pathExists
  let hasPriv ← privPath.pathExists
  let mut privMap : Std.HashMap Name ConstantInfo := {}
  let mut modulePrivateChecked : Bool := false
  let md ←
    if hasPriv then
      let parts :=
        if hasServer then #[basePath, serverPath, privPath]
        else #[basePath, privPath]
      let loaded ← readModuleDataParts parts
      if h0 : 0 < loaded.size then
        let (baseMd, _) := loaded[0]
        if hLast : loaded.size - 1 < loaded.size then
          let (privMd, _) := loaded[loaded.size - 1]
          for pci in privMd.constants do
            privMap := privMap.insert pci.name pci
          modulePrivateChecked := true
        pure baseMd
      else
        throw <| IO.userError s!"readModuleDataParts returned empty array for {file}"
    else
      let (baseMd, _) ← readModuleData file
      pure baseMd
  let mut emitted : Nat := 0
  let mut filtered : Nat := 0
  let mut truncated : Bool := false
  for ci in md.constants do
    if emitted ≥ o.maxDecls then
      truncated := true
      break
    if !o.includeInternal && (ci.name.isInternal || isPrivateName ci.name) then
      filtered := filtered + 1
      continue
    let effectiveCi : ConstantInfo :=
      if modulePrivateChecked then
        match ci with
        | .axiomInfo _ =>
          match privMap[ci.name]? with
          | some (.thmInfo d) => .thmInfo d
          | some (.defnInfo d) => .defnInfo d
          | _ => ci
        | _ => ci
      else ci
    if let some row := record o file effectiveCi modulePrivateChecked then
      IO.println row.compress
      emitted := emitted + 1
    else
      filtered := filtered + 1
  return (emitted, filtered, truncated)

partial def parse : List String → Opts → List String → IO (Opts × List String)
  | [], o, files => pure (o, files.reverse)
  | "--include-proofs" :: rest, o, files => parse rest { o with includeProofs := true } files
  | "--include-internal" :: rest, o, files => parse rest { o with includeInternal := true } files
  | "--max" :: n :: rest, o, files => parse rest { o with maxDecls := n.toNat! } files
  | "--max-body-nodes" :: n :: rest, o, files => parse rest { o with maxBodyNodes := n.toNat! } files
  | "--module" :: m :: rest, o, files => parse rest { o with moduleOverride := some m } files
  | "--env-query" :: rest, o, files => parse rest { o with envQuery := true } files
  | "--decl" :: d :: rest, o, files => parse rest { o with decls := o.decls ++ [d] } files
  | f :: rest, o, files => parse rest o (f :: files)

/-- Env-query mode: import one module and export the elaborated records of
    the named declarations (verification theorems and candidate
    declarations alike) in the same record/tree encoding as `scan`. -/
def envQuery (o : Opts) : IO Unit := do
  let some modName := o.moduleOverride
    | throw <| IO.userError "--env-query requires --module NAME"
  let some mod := Syntax.decodeNameLit ("`" ++ modName)
    | throw <| IO.userError s!"undecodable module name {modName}"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod }] {}
  let mut emitted : Nat := 0
  let mut omitted : Nat := 0
  for d in o.decls do
    let decoded := Syntax.decodeNameLit ("`" ++ d)
    let found : Bool := match decoded with
      | none => false
      | some n => (env.find? n).isSome
    let row : Json := match decoded with
      | none => Json.mkObj [("requested_name", toJson d),
          ("found", toJson false), ("record", Json.null),
          ("error", toJson "undecodable declaration name")]
      | some n => match env.find? n with
        | none => Json.mkObj [("requested_name", toJson d),
            ("found", toJson false), ("record", Json.null),
            ("error", toJson "declaration not found in imported environment")]
        | some ci => Json.mkObj [("requested_name", toJson d),
            ("found", toJson true),
            ("record", (record o modName ci).getD Json.null)]
    IO.println row.compress
    if found then emitted := emitted + 1 else omitted := omitted + 1
  emitReceipt o modName emitted omitted false "emitted" true

end ExportIR

def main (args : List String) : IO Unit := do
  -- A batch uses one Lean process but a separate identity and receipt per artifact.
  if let "--pairs" :: rest := args then
    let (o, items) ← ExportIR.parse rest {} []
    if items.isEmpty || items.length % 2 != 0 || o.envQuery || o.moduleOverride.isSome then
      throw <| IO.userError "expected --pairs [flags] MODULE FILE [MODULE FILE ...]"
    let pairs := items.toArray
    for i in [:pairs.size / 2] do
      let file := pairs[2*i+1]!
      let opts := { o with moduleOverride := some pairs[2*i]! }
      let (emitted, filtered, truncated) ← ExportIR.scan opts file
      ExportIR.emitReceipt opts file emitted filtered truncated "emitted" true
    return
  let (o, files) ← ExportIR.parse args {} []
  if o.envQuery then
    if o.decls.isEmpty then
      IO.eprintln "usage: ExportIR --env-query --module M --decl NAME [--decl NAME ...]"
      IO.Process.exit 2
    ExportIR.envQuery o
    return
  if files.isEmpty then
    IO.eprintln "usage: ExportIR [--include-proofs] [--include-internal] [--max N] [--module M] file.olean ..."
    IO.Process.exit 2
  for f in files do
    let (emitted, filtered, truncated) ← ExportIR.scan o f
    ExportIR.emitReceipt o f emitted filtered truncated "emitted" o.moduleOverride.isSome
