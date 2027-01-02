//! Evidence manifest v1 and its gate (EC-16b). AuthorityEffect: None.
//!
//! A committed *spec* (`omega.evidence_spec.v1`) names, per obligation, the
//! contract, the Rust sources, the Lean theorem and the correspondence check
//! that evidence an operation. `bind` computes an `omega.evidence_manifest.v1`
//! from the tree: content digests of every named input, the Lean statement and
//! axioms exported from the compiled environment, the build exit and log digest,
//! the Rust toolchain and package closure, and four separate statuses. `check`
//! recomputes every input digest from the tree and refuses, by name, evidence
//! that is MISSING, STALE or FAILED. A manifest whose inputs all match is
//! accepted as a cache, so Lean is not rebuilt on every check.
//!
//! What this binds is bytes. It cannot judge whether a Lean statement is the
//! right one, and the correspondence status is only as wide as the declared
//! check. Trusted: the Lean kernel and toolchain, rustc, SHA-256 and this file.
//! The cached manifest's provenance and the completeness of declared checker
//! inputs are also trusted: matching hashes do not authenticate a fabricated run.
//! The manifest binds inputs only; the binary that ran is bound afterwards
//! (EXE-03), so the build is not circular.

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::validation::lean_obligations::{declared_theorems, imports, lean_lib_roots};

pub const SPEC_SCHEMA: &str = "omega.evidence_spec.v1";
pub const MANIFEST_SCHEMA: &str = "omega.evidence_manifest.v1";
/// Where `replay` lives: the verifier report of a recorded run (RPL-01).
pub const REPLAY_STATUS: &str = "NOT_IN_BUILD_MANIFEST";

// ---------------------------------------------------------------- spec

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct EvidenceSpec {
    pub schema: String,
    pub operation: String,
    /// Repo-relative path of the Codex pin record, bound by digest.
    #[serde(default)]
    pub codex_pin: Option<String>,
    pub rust: RustSpec,
    /// Axioms a theorem may depend on; any other is FAILED.
    pub allowed_axioms: Vec<String>,
    /// Repo-relative path of the Lean export script.
    pub lean_export_script: String,
    pub obligations: Vec<ObligationSpec>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct RustSpec {
    /// Repo-relative path of the Cargo workspace manifest.
    pub workspace_manifest: String,
    pub cargo_lock: String,
    pub package: String,
    pub profile: String,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct ObligationSpec {
    pub id: String,
    /// Repo-relative file contracts that carry this obligation.
    pub contracts: Vec<String>,
    pub rust_sources: Vec<String>,
    #[serde(default)]
    pub lean: Option<LeanSpec>,
    #[serde(default)]
    pub correspondence: Option<CorrespondenceSpec>,
    /// Why an absent `lean` or `correspondence` is owed, by ticket.
    #[serde(default)]
    pub owed: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct LeanSpec {
    /// Repo-relative Lean package directory (holds the lakefile).
    pub package_dir: String,
    pub module: String,
    /// The theorems that together discharge the obligation, all in `module`.
    /// The leg passes only when every one builds, exports, matches its
    /// expected statement digest and stays within the allowed axioms.
    pub theorems: Vec<TheoremSpec>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct TheoremSpec {
    /// Fully qualified theorem name.
    pub name: String,
    /// The statement digest the Codex slice publishes, when it does. The
    /// export script prints the statement by the Codex table's method, so the
    /// two digests are comparable.
    #[serde(default)]
    pub expected_statement_sha256: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct CorrespondenceSpec {
    /// argv run from the repository root; exit 0 is PASSED.
    pub command: Vec<String>,
    /// Checker implementation and data dependencies, all repo-relative.
    /// A reviewer must ensure this includes the command's transitive inputs.
    pub inputs: Vec<String>,
    /// Repo-relative record the command writes, bound by digest.
    pub record: String,
}

// ---------------------------------------------------------------- findings

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub enum Kind {
    Missing,
    Stale,
    Failed,
    Owed,
    Malformed,
}

impl Kind {
    pub fn as_str(self) -> &'static str {
        match self {
            Kind::Missing => "MISSING",
            Kind::Stale => "STALE",
            Kind::Failed => "FAILED",
            Kind::Owed => "OWED",
            Kind::Malformed => "MALFORMED",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Finding {
    pub kind: Kind,
    /// The obligation id, or `-` for a manifest-wide item.
    pub obligation: String,
    /// The field that disagrees, such as `lean.import_closure`.
    pub field: String,
    pub detail: String,
}

impl Finding {
    fn new(kind: Kind, obligation: &str, field: &str, detail: impl Into<String>) -> Self {
        Self { kind, obligation: obligation.to_owned(), field: field.to_owned(), detail: detail.into() }
    }
    pub fn line(&self) -> String {
        format!("{} {} {}: {}", self.kind.as_str(), self.obligation, self.field, self.detail)
    }
}

/// The gate's verdict over a set of findings.
pub fn refuses(findings: &[Finding], require_complete: bool) -> bool {
    findings.iter().any(|f| match f.kind {
        Kind::Owed => require_complete,
        _ => true,
    })
}

// ---------------------------------------------------------------- toolchain

/// The output of an external tool the manifest records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanBuild {
    pub exit: i32,
    pub log: Vec<u8>,
}

/// External programs, behind a trait so tests run without Lean or cargo.
pub trait Toolchain {
    fn rustc_vv(&self) -> Result<String, String>;
    /// Sorted `name@version source` lines of the package's non-dev closure,
    /// plus the package's enabled features.
    fn cargo_closure(&self, workspace_manifest: &Path, package: &str)
        -> Result<(Vec<String>, Vec<String>), String>;
    fn lean_build(&self, package_dir: &Path, module: &str) -> Result<LeanBuild, String>;
    /// The export script's JSON line, or its exit code and stderr.
    /// `{"module", "theorems": [{"theorem", "statement", "axioms"}]}` in the
    /// order given.
    fn lean_export(&self, package_dir: &Path, script: &Path, module: &str, theorems: &[String])
        -> Result<Value, String>;
    fn run(&self, root: &Path, argv: &[String]) -> Result<i32, String>;
}

/// The real programs on `PATH` (`rustc`, `cargo`, `lake`).
pub struct SystemToolchain {
    pub lake: PathBuf,
}

impl Default for SystemToolchain {
    fn default() -> Self {
        Self { lake: PathBuf::from("lake") }
    }
}

fn output(cmd: &mut std::process::Command) -> Result<std::process::Output, String> {
    cmd.output().map_err(|e| format!("{:?}: {e}", cmd.get_program()))
}

impl Toolchain for SystemToolchain {
    fn rustc_vv(&self) -> Result<String, String> {
        let out = output(std::process::Command::new("rustc").arg("-vV"))?;
        if !out.status.success() {
            return Err(format!("rustc -vV exited {}", out.status));
        }
        Ok(String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n"))
    }

    fn cargo_closure(&self, workspace_manifest: &Path, package: &str)
        -> Result<(Vec<String>, Vec<String>), String> {
        // `cargo tree` resolves offline for the host platform, which `rustc -vV`
        // binds; `cargo metadata` would need every platform's crates.
        let out = output(std::process::Command::new("cargo").args(["tree", "--manifest-path"])
            .arg(workspace_manifest)
            .args(["-p", package, "--locked", "--offline", "-e", "normal,build", "--prefix", "none", "-f", "{p}|{f}"]))?;
        if !out.status.success() {
            return Err(format!("cargo tree exited {}: {}", out.status,
                String::from_utf8_lossy(&out.stderr).trim()));
        }
        Ok(tree_closure(&String::from_utf8_lossy(&out.stdout)))
    }

    fn lean_build(&self, package_dir: &Path, module: &str) -> Result<LeanBuild, String> {
        let out = output(std::process::Command::new(&self.lake).arg("build").arg(module).current_dir(package_dir))?;
        let mut log = out.stdout;
        log.extend_from_slice(&out.stderr);
        Ok(LeanBuild { exit: out.status.code().unwrap_or(-1), log })
    }

    fn lean_export(&self, package_dir: &Path, script: &Path, module: &str, theorems: &[String])
        -> Result<Value, String> {
        let out = output(std::process::Command::new(&self.lake)
            .args(["env", "lean", "--run"]).arg(script).arg(module).args(theorems)
            .current_dir(package_dir))?;
        if !out.status.success() {
            return Err(format!("export exited {}: {}", out.status.code().unwrap_or(-1),
                String::from_utf8_lossy(&out.stderr).trim()));
        }
        serde_json::from_slice(&out.stdout).map_err(|e| format!("export output: {e}"))
    }

    fn run(&self, root: &Path, argv: &[String]) -> Result<i32, String> {
        let (program, args) = argv.split_first().ok_or("empty correspondence command")?;
        let status = std::process::Command::new(program).args(args).current_dir(root)
            .status().map_err(|e| format!("{program}: {e}"))?;
        Ok(status.code().unwrap_or(-1))
    }
}

/// Sorted, de-duplicated package lines of `cargo tree -f "{p}|{f}"` output,
/// with local paths replaced by `(path)` so the lines are machine-independent,
/// and the first (root) line's features.
pub fn tree_closure(text: &str) -> (Vec<String>, Vec<String>) {
    let mut lines = BTreeSet::new();
    let mut features = Vec::new();
    for (i, line) in text.lines().map(str::trim).filter(|l| !l.is_empty()).enumerate() {
        let (package, feats) = line.split_once('|').unwrap_or((line, ""));
        if i == 0 {
            features = feats.split(',').map(str::trim).filter(|f| !f.is_empty()).map(str::to_owned).collect();
        }
        let package = package.replace(" (*)", "").replace(" (proc-macro)", "");
        let package = match package.split_once(" (") {
            Some((head, tail)) if tail.starts_with('/') || tail.as_bytes().get(1) == Some(&b':') => format!("{head} (path)"),
            _ => package.trim().to_owned(),
        };
        lines.insert(package);
    }
    (lines.into_iter().collect(), features)
}

// ---------------------------------------------------------------- digests

pub fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

fn lines_sha256(lines: &[String]) -> String {
    sha256_hex(lines.join("\n").as_bytes())
}

/// `{path, sha256}` of a repo-relative file, or a MISSING finding.
fn file_digest(root: &Path, rel: &str) -> Result<Value, String> {
    let bytes = std::fs::read(root.join(rel)).map_err(|e| format!("{rel}: {e}"))?;
    Ok(json!({"path": rel, "sha256": sha256_hex(&bytes)}))
}

fn read(root: &Path, rel: &str) -> Result<String, String> {
    std::fs::read_to_string(root.join(rel)).map_err(|e| format!("{rel}: {e}"))
}

fn join(dir: &str, rel: &str) -> String {
    if dir.is_empty() || dir == "." { rel.to_owned() } else { format!("{}/{rel}", dir.trim_end_matches('/')) }
}

/// The package's own `.lean` files the module imports, transitively, by
/// repo-relative path. Imports outside the package's `lean_lib` roots are the
/// toolchain's only for Init/Lean/Std/Lake. Other dependencies must not be
/// silently credited as cached proof inputs until their closure is supported.
pub fn import_closure(root: &Path, package_dir: &str, lakefile: (&str, &str), module: &str)
    -> Result<Vec<String>, String> {
    let roots = lean_lib_roots(lakefile.0, lakefile.1);
    let in_package = |m: &str| roots.iter().any(|r| m == r || m.starts_with(&format!("{r}.")));
    let (mut seen, mut todo, mut files) = (BTreeSet::new(), vec![module.to_owned()], Vec::new());
    while let Some(m) = todo.pop() {
        if !seen.insert(m.clone()) {
            continue;
        }
        let rel = join(package_dir, &format!("{}.lean", m.replace('.', "/")));
        if !in_package(&m) && !root.join(&rel).is_file() {
            if matches!(m.split('.').next(), Some("Init" | "Lean" | "Std" | "Lake")) {
                continue;
            }
            return Err(format!("UNBOUND_LEAN_IMPORT {m}: external dependency closure is not supported"));
        }
        let text = read(root, &rel)?;
        todo.extend(imports(&text));
        files.push(rel);
    }
    files.sort();
    Ok(files)
}

fn find_lakefile(root: &Path, package_dir: &str) -> Result<(String, String), String> {
    for name in ["lakefile.toml", "lakefile.lean"] {
        let rel = join(package_dir, name);
        if let Ok(text) = read(root, &rel) {
            return Ok((rel, text));
        }
    }
    Err(format!("{package_dir}: no lakefile.toml or lakefile.lean"))
}

fn optional_file(root: &Path, rel: &str) -> Value {
    file_digest(root, rel).unwrap_or_else(|_| json!({"path": rel, "sha256": null}))
}

/// `{id, version}` read from a file contract.
fn contract_identity(text: &str) -> (Option<String>, Option<String>) {
    let yaml: serde_yaml::Value = serde_yaml::from_str(text).unwrap_or(serde_yaml::Value::Null);
    let id = yaml.get("contract_id").and_then(|v| v.as_str()).map(str::to_owned);
    let version = id.as_deref().and_then(|i| i.rsplit(":v").next()).map(str::to_owned);
    (id, version)
}

/// Every digest of the tree that `check` recomputes without running Lean.
/// The values are the manifest's own field values, keyed by field path.
fn tree_inputs(root: &Path, spec_path: &str, spec: &EvidenceSpec, tools: &dyn Toolchain)
    -> (BTreeMap<(String, String), Value>, Vec<Finding>) {
    let mut inputs = BTreeMap::new();
    let mut findings = Vec::new();
    let mut put = |o: &str, field: &str, value: Result<Value, String>, findings: &mut Vec<Finding>| {
        match value {
            Ok(v) => { inputs.insert((o.to_owned(), field.to_owned()), v); }
            Err(e) => findings.push(Finding::new(Kind::Missing, o, field, e)),
        }
    };
    put("-", "spec", file_digest(root, spec_path), &mut findings);
    if let Some(pin) = &spec.codex_pin {
        put("-", "codex.pin", file_digest(root, pin), &mut findings);
    }
    put("-", "lean_export_script", file_digest(root, &spec.lean_export_script), &mut findings);
    put("-", "rust.cargo_lock", file_digest(root, &spec.rust.cargo_lock), &mut findings);
    put("-", "rust.rustc_vv", tools.rustc_vv().map(Value::from), &mut findings);
    let closure = tools.cargo_closure(&root.join(&spec.rust.workspace_manifest), &spec.rust.package)
        .map(|(lines, features)| json!({"sha256": lines_sha256(&lines), "packages": lines.len(), "features": features}));
    put("-", "rust.package_closure", closure, &mut findings);
    for o in &spec.obligations {
        let contracts: Result<Vec<Value>, String> = o.contracts.iter().map(|path| read(root, path).map(|text| {
            let (id, version) = contract_identity(&text);
            json!({"path": path, "sha256": sha256_hex(text.as_bytes()), "id": id, "version": version})
        })).collect();
        put(&o.id, "contracts", contracts.map(Value::from), &mut findings);
        let sources: Result<Vec<Value>, String> = o.rust_sources.iter().map(|s| file_digest(root, s)).collect();
        put(&o.id, "rust_sources", sources.map(Value::from), &mut findings);
        if let Some(lean) = &o.lean {
            let lean_inputs = find_lakefile(root, &lean.package_dir).and_then(|(path, text)| {
                let closure = import_closure(root, &lean.package_dir, (&path, &text), &lean.module)?;
                let files: Result<Vec<Value>, String> = closure.iter().map(|f| file_digest(root, f)).collect();
                Ok(json!({
                    "lakefile": {"path": path, "sha256": sha256_hex(text.as_bytes())},
                    "lake_manifest": optional_file(root, &join(&lean.package_dir, "lake-manifest.json")),
                    "toolchain": file_digest(root, &join(&lean.package_dir, "lean-toolchain"))?,
                    "import_closure": files?,
                }))
            });
            put(&o.id, "lean.inputs", lean_inputs, &mut findings);
        }
        if let Some(c) = &o.correspondence {
            let files: Result<Vec<Value>, String> = c.inputs.iter().map(|p| file_digest(root, p)).collect();
            put(&o.id, "correspondence.inputs", files.map(Value::from), &mut findings);
            put(&o.id, "correspondence.record", file_digest(root, &c.record), &mut findings);
        }
    }
    (inputs, findings)
}

// ---------------------------------------------------------------- bind

/// Statuses of one obligation, kept separate.
fn structural_status(root: &Path, lean: Option<&LeanSpec>) -> &'static str {
    let Some(lean) = lean else { return "OPEN" };
    let rel = join(&lean.package_dir, &format!("{}.lean", lean.module.replace('.', "/")));
    match read(root, &rel) {
        Ok(text) => {
            let declared = declared_theorems(&text);
            if lean.theorems.iter().all(|t| declared.contains(&t.name)) { "RESOLVED" } else { "UNRESOLVED" }
        }
        _ => "UNRESOLVED",
    }
}

fn theorem_names(lean: &LeanSpec) -> Vec<String> {
    lean.theorems.iter().map(|t| t.name.clone()).collect()
}

fn bind_lean(root: &Path, spec: &EvidenceSpec, lean: &LeanSpec, tools: &dyn Toolchain) -> Value {
    let dir = root.join(&lean.package_dir);
    let names = theorem_names(lean);
    let mut record = json!({"module": lean.module, "theorems": names.iter().map(|n| json!({"theorem": n})).collect::<Vec<_>>()});
    let failed = |mut r: Value, why: String| { r["status"] = json!("FAILED"); r["failure"] = json!(why); r };
    let build = match tools.lean_build(&dir, &lean.module) {
        Ok(b) => b,
        Err(e) => return failed(record, format!("LEAN_TOOLCHAIN_UNAVAILABLE {e}")),
    };
    record["build_exit"] = json!(build.exit);
    record["build_log_sha256"] = json!(sha256_hex(&build.log));
    if build.exit != 0 {
        return failed(record, format!("LEAN_BUILD_FAILED exit {}", build.exit));
    }
    // Lake runs in the package directory, so the script path must be absolute.
    let script = std::fs::canonicalize(root.join(&spec.lean_export_script))
        .unwrap_or_else(|_| root.join(&spec.lean_export_script));
    let exported = match tools.lean_export(&dir, &script, &lean.module, &names) {
        Ok(v) => v,
        Err(e) => return failed(record, format!("LEAN_EXPORT_FAILED {e}")),
    };
    let rows = exported["theorems"].as_array().cloned().unwrap_or_default();
    if rows.len() != names.len() {
        return failed(record, format!("LEAN_EXPORT_MALFORMED {} theorems for {} named", rows.len(), names.len()));
    }
    let mut entries = Vec::new();
    let mut failures = Vec::new();
    for ((theorem, wanted), row) in names.iter().zip(&lean.theorems).zip(&rows) {
        if row["theorem"] != json!(theorem) {
            return failed(record, format!("LEAN_EXPORT_MALFORMED expected {theorem}, export has {}", row["theorem"]));
        }
        let Some(statement) = row["statement"].as_str().filter(|s| !s.trim().is_empty()) else {
            return failed(record, format!("LEAN_EXPORT_MALFORMED statement of {theorem}"));
        };
        let Some(axioms) = row["axioms"].as_array().and_then(|a|
            a.iter().map(|v| v.as_str().map(str::to_owned)).collect::<Option<Vec<_>>>()) else {
            return failed(record, format!("LEAN_EXPORT_MALFORMED axioms of {theorem}"));
        };
        let digest = sha256_hex(statement.as_bytes());
        if let Some(expected) = &wanted.expected_statement_sha256 {
            if &digest != expected {
                failures.push(format!("STATEMENT_CHANGED {theorem} expected {expected}"));
            }
        }
        let disallowed: Vec<&String> = axioms.iter().filter(|a| !spec.allowed_axioms.contains(a)).collect();
        if !disallowed.is_empty() {
            failures.push(format!("AXIOM_NOT_ALLOWED {theorem} {disallowed:?}"));
        }
        entries.push(json!({"theorem": theorem, "statement_sha256": digest, "axioms": axioms}));
    }
    record["theorems"] = json!(entries);
    if !failures.is_empty() {
        return failed(record, failures.join("; "));
    }
    record["status"] = json!("PASSED");
    record
}

/// Compute a manifest from the tree, running Lean and the correspondence
/// checks. Findings are the inputs that could not be read; statuses that
/// failed are recorded in the manifest for `check` to refuse by name.
pub fn bind(root: &Path, spec_path: &str, tools: &dyn Toolchain) -> Result<(Value, Vec<Finding>), Finding> {
    let spec = load_spec(root, spec_path)?;
    // Run Lean and the correspondence commands first: they may write files
    // (a lake manifest, a record) that the input digests must then see.
    let mut runs: Vec<(Value, Value)> = Vec::new();
    for o in &spec.obligations {
        let lean = match &o.lean {
            Some(l) => bind_lean(root, &spec, l, tools),
            None => json!({"status": "OWED"}),
        };
        let correspondence = match &o.correspondence {
            Some(c) => match tools.run(root, &c.command) {
                Ok(0) => json!({"status": "PASSED", "command": c.command}),
                Ok(code) => json!({"status": "FAILED", "command": c.command, "failure": format!("CORRESPONDENCE_FAILED exit {code}")}),
                Err(e) => json!({"status": "FAILED", "command": c.command, "failure": format!("CORRESPONDENCE_NOT_RUN {e}")}),
            },
            None => json!({"status": "OWED"}),
        };
        runs.push((lean, correspondence));
    }
    let (inputs, findings) = tree_inputs(root, spec_path, &spec, tools);
    let get = |o: &str, f: &str| inputs.get(&(o.to_owned(), f.to_owned())).cloned().unwrap_or(Value::Null);
    let codex = spec.codex_pin.as_ref().map(|pin| {
        let record: Value = read(root, pin).ok().and_then(|t| serde_json::from_str(&t).ok()).unwrap_or(Value::Null);
        json!({
            "pin": get("-", "codex.pin"),
            "commit": record["codex"]["commit"],
            "claims": record["codex"]["claims"],
            "files": record["codex"]["files"],
        })
    });
    let mut obligations = Vec::new();
    for (o, (mut lean, mut correspondence)) in spec.obligations.iter().zip(runs) {
        if o.lean.is_some() {
            lean["inputs"] = get(&o.id, "lean.inputs");
        }
        if o.correspondence.is_some() {
            correspondence["inputs"] = get(&o.id, "correspondence.inputs");
            correspondence["record"] = get(&o.id, "correspondence.record");
        }
        obligations.push(json!({
            "id": o.id,
            "owed": o.owed,
            "contracts": get(&o.id, "contracts"),
            "rust_sources": get(&o.id, "rust_sources"),
            "statuses": {
                "structural": structural_status(root, o.lean.as_ref()),
                "lean": lean["status"],
                "correspondence": correspondence["status"],
                "replay": REPLAY_STATUS,
            },
            "lean": lean,
            "correspondence": correspondence,
        }));
    }
    let manifest = json!({
        "schema": MANIFEST_SCHEMA,
        "authority_effect": "None",
        "operation": spec.operation,
        "spec": get("-", "spec"),
        "lean_export_script": get("-", "lean_export_script"),
        "codex": codex,
        "rust": {
            "cargo_lock": get("-", "rust.cargo_lock"),
            "rustc_vv": get("-", "rust.rustc_vv"),
            "package": spec.rust.package,
            "profile": spec.rust.profile,
            "package_closure": get("-", "rust.package_closure"),
        },
        "obligations": obligations,
    });
    Ok((manifest, findings))
}

fn load_spec(root: &Path, spec_path: &str) -> Result<EvidenceSpec, Finding> {
    let text = read(root, spec_path).map_err(|e| Finding::new(Kind::Missing, "-", "spec", e))?;
    let spec: EvidenceSpec = serde_json::from_str(&text)
        .map_err(|e| Finding::new(Kind::Malformed, "-", "spec", e.to_string()))?;
    if spec.schema != SPEC_SCHEMA {
        return Err(Finding::new(Kind::Malformed, "-", "spec", format!("schema {} is not {SPEC_SCHEMA}", spec.schema)));
    }
    let ids: BTreeSet<_> = spec.obligations.iter().map(|o| o.id.as_str()).collect();
    if ids.is_empty() || ids.contains("") || ids.len() != spec.obligations.len() {
        return Err(Finding::new(Kind::Malformed, "-", "spec", "obligations require unique, nonempty ids"));
    }
    for lean in spec.obligations.iter().filter_map(|o| o.lean.as_ref()) {
        let names: BTreeSet<&str> = lean.theorems.iter().map(|t| t.name.as_str()).collect();
        if names.is_empty() || names.contains("") || names.len() != lean.theorems.len() {
            return Err(Finding::new(Kind::Malformed, "-", "spec", "lean requires unique, nonempty theorem names"));
        }
    }
    if spec.obligations.iter().filter_map(|o| o.correspondence.as_ref()).any(|c| c.inputs.is_empty() || c.command.is_empty()) {
        return Err(Finding::new(Kind::Malformed, "-", "spec", "correspondence requires command and implementation inputs"));
    }
    Ok(spec)
}

/// Canonical bytes: sorted keys, two-space indent, LF, trailing newline.
pub fn render(manifest: &Value) -> String {
    fn sort(v: &Value) -> Value {
        match v {
            Value::Object(m) => Value::Object(m.iter().map(|(k, v)| (k.clone(), sort(v)))
                .collect::<BTreeMap<_, _>>().into_iter().collect()),
            Value::Array(a) => Value::Array(a.iter().map(sort).collect()),
            other => other.clone(),
        }
    }
    let mut text = serde_json::to_string_pretty(&sort(manifest)).unwrap_or_default();
    text.push('\n');
    text
}

// ---------------------------------------------------------------- check

/// Recompute every input digest and compare with `manifest_path`. Lean is not
/// rerun: a manifest whose Lean inputs all match is the cached result.
pub fn check(root: &Path, spec_path: &str, manifest_path: &str, tools: &dyn Toolchain) -> Vec<Finding> {
    let spec = match load_spec(root, spec_path) {
        Ok(s) => s,
        Err(f) => return vec![f],
    };
    let manifest: Value = match read(root, manifest_path) {
        Err(e) => return vec![Finding::new(Kind::Missing, "-", "manifest", e)],
        Ok(text) => match serde_json::from_str(&text) {
            Ok(v) => v,
            Err(e) => return vec![Finding::new(Kind::Malformed, "-", "manifest", e.to_string())],
        },
    };
    if manifest["schema"] != MANIFEST_SCHEMA {
        return vec![Finding::new(Kind::Malformed, "-", "manifest", format!("schema is not {MANIFEST_SCHEMA}"))];
    }
    let (inputs, mut findings) = tree_inputs(root, spec_path, &spec, tools);
    for (field, valid) in [
        ("authority_effect", manifest["authority_effect"] == "None"),
        ("operation", manifest["operation"] == spec.operation),
        ("rust.package", manifest["rust"]["package"] == spec.rust.package),
        ("rust.profile", manifest["rust"]["profile"] == spec.rust.profile),
    ] {
        if !valid { findings.push(Finding::new(Kind::Malformed, "-", field, "does not match the spec")); }
    }
    let recorded = |o: &str, field: &str| -> Value {
        let obligation = |id: &str| manifest["obligations"].as_array().into_iter().flatten()
            .find(|x| x["id"] == id).cloned().unwrap_or(Value::Null);
        match (o, field) {
            ("-", "spec") => manifest["spec"].clone(),
            ("-", "codex.pin") => manifest["codex"]["pin"].clone(),
            ("-", "lean_export_script") => manifest["lean_export_script"].clone(),
            ("-", "rust.cargo_lock") => manifest["rust"]["cargo_lock"].clone(),
            ("-", "rust.rustc_vv") => manifest["rust"]["rustc_vv"].clone(),
            ("-", "rust.package_closure") => manifest["rust"]["package_closure"].clone(),
            (id, "lean.inputs") => obligation(id)["lean"]["inputs"].clone(),
            (id, "correspondence.record") => obligation(id)["correspondence"]["record"].clone(),
            (id, "correspondence.inputs") => obligation(id)["correspondence"]["inputs"].clone(),
            (id, f) => obligation(id)[f].clone(),
        }
    };
    for ((o, field), now) in &inputs {
        let then = recorded(o, field);
        if then.is_null() {
            findings.push(Finding::new(Kind::Missing, o, field, "not in the manifest; rebind"));
        } else if &then != now {
            findings.push(Finding::new(Kind::Stale, o, field, stale_detail(&then, now)));
        }
    }
    let ids: BTreeSet<&str> = spec.obligations.iter().map(|o| o.id.as_str()).collect();
    let recorded_ids: BTreeSet<&str> = manifest["obligations"].as_array().into_iter().flatten()
        .filter_map(|x| x["id"].as_str()).collect();
    if manifest["obligations"].as_array().map(|a| a.len()) != Some(recorded_ids.len()) {
        findings.push(Finding::new(Kind::Malformed, "-", "obligations", "missing array, duplicate or malformed ids"));
    }
    for id in ids.symmetric_difference(&recorded_ids) {
        findings.push(Finding::new(Kind::Stale, id, "obligations", "the spec and the manifest list different obligations"));
    }
    for o in manifest["obligations"].as_array().into_iter().flatten() {
        let id = o["id"].as_str().unwrap_or("?");
        let declared = spec.obligations.iter().find(|s| s.id == id);
        for part in ["lean", "correspondence"] {
            let present = declared.map(|s| if part == "lean" { s.lean.is_some() } else { s.correspondence.is_some() }).unwrap_or(false);
            if (!present && o[part]["status"] != "OWED") || o["statuses"][part] != o[part]["status"] {
                findings.push(Finding::new(Kind::Malformed, id, part, "status contradicts the spec or status summary"));
            }
            if o[part]["status"] == "PASSED" {
                let digest = |v: &Value| v.as_str().map(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())).unwrap_or(false);
                let valid = if part == "lean" {
                    declared.and_then(|s| s.lean.as_ref()).map(|l| {
                        let rows = o[part]["theorems"].as_array().cloned().unwrap_or_default();
                        o[part]["module"] == l.module
                        && o[part]["build_exit"] == 0 && digest(&o[part]["build_log_sha256"])
                        && rows.len() == l.theorems.len()
                        && rows.iter().zip(&l.theorems).all(|(r, t)| r["theorem"] == json!(t.name)
                            && digest(&r["statement_sha256"])
                            && r["axioms"].as_array().map(|a| a.iter().all(|v| v.as_str().is_some())).unwrap_or(false))
                    }).unwrap_or(false)
                } else {
                    declared.and_then(|s| s.correspondence.as_ref()).map(|c|
                        o[part]["command"] == json!(c.command) && !o[part]["record"].is_null()
                    ).unwrap_or(false)
                };
                if !valid { findings.push(Finding::new(Kind::Malformed, id, part, "PASSED requires complete evidence for the declared leg")); }
            }
            match o[part]["status"].as_str() {
                Some("PASSED") => {}
                Some("OWED") => findings.push(Finding::new(Kind::Owed, id, part,
                    o["owed"].as_array().map(|a| a.iter().filter_map(|t| t.as_str()).collect::<Vec<_>>().join(", "))
                        .filter(|s| !s.is_empty()).unwrap_or_else(|| "no ticket named".to_owned()))),
                Some("FAILED") => findings.push(Finding::new(Kind::Failed, id, part,
                    o[part]["failure"].as_str().unwrap_or("no failure recorded"))),
                other => findings.push(Finding::new(Kind::Malformed, id, part, format!("status {other:?}"))),
            }
        }
        for row in o["lean"]["theorems"].as_array().into_iter().flatten() {
            let theorem = row["theorem"].as_str().unwrap_or("?");
            for a in row["axioms"].as_array().into_iter().flatten().filter_map(|a| a.as_str()) {
                if !spec.allowed_axioms.iter().any(|x| x == a) {
                    findings.push(Finding::new(Kind::Failed, id, "lean.axioms", format!("AXIOM_NOT_ALLOWED {theorem} {a}")));
                }
            }
            let expected = declared.and_then(|s| s.lean.as_ref())
                .and_then(|l| l.theorems.iter().find(|t| t.name == theorem))
                .and_then(|t| t.expected_statement_sha256.clone());
            if let (Some(expected), Some(got)) = (expected, row["statement_sha256"].as_str()) {
                if expected != got {
                    findings.push(Finding::new(Kind::Failed, id, "lean.statement_sha256",
                        format!("STATEMENT_CHANGED {theorem} expected {expected}, manifest has {got}")));
                }
            }
        }
    }
    findings.sort();
    findings.dedup();
    findings
}

/// Name the first differing file inside a digest record, when there is one.
fn stale_detail(then: &Value, now: &Value) -> String {
    let files = |v: &Value| -> BTreeMap<String, Value> {
        let mut out = BTreeMap::new();
        let mut walk = vec![v.clone()];
        while let Some(x) = walk.pop() {
            match x {
                Value::Object(m) => {
                    if let (Some(Value::String(p)), Some(s)) = (m.get("path"), m.get("sha256")) {
                        out.insert(p.clone(), s.clone());
                    }
                    walk.extend(m.values().cloned());
                }
                Value::Array(a) => walk.extend(a),
                _ => {}
            }
        }
        out
    };
    let (a, b) = (files(then), files(now));
    let changed: Vec<&String> = a.keys().chain(b.keys()).collect::<BTreeSet<_>>().into_iter()
        .filter(|k| a.get(*k) != b.get(*k)).collect();
    if changed.is_empty() {
        "recorded value differs from the tree".to_owned()
    } else {
        format!("changed: {}", changed.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", "))
    }
}
