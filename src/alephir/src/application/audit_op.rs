//! `aleph-ir audit` (TARGET 008): one command from a Lean project (or an
//! existing export / corpus database) to a self-contained audit dossier.
//!
//! AuthorityEffect: None. Steps:
//!
//! 1. `--project`: `sync` (import graph, TARGET 005) then `export-pool` in
//!    environment mode with proofs (native `aleph-export-ir`), then the done
//!    shards of this output directory, each checked against its recorded
//!    SHA-256. Otherwise the given `--jsonl` files or `--db`.
//! 2. One read of the corpus: L2a/L2b statement keys (TARGET 007), the
//!    census inputs and the audit facts (dependencies, attributes).
//! 3. Transitive axiom / sorry / unsafe census (TARGET 007).
//! 4. Duplicate clusters (equal L2a keys) and dependency hubs.
//! 5. `--verify-top K`: the hardened Lean verifier (TARGET 001) replays
//!    `@rep = @member` by `rfl` for the top K clusters.
//! 6. The trim certificate (`domain::audit::trim_report`).
//! 7. `audit.json`, `audit.md`, `replay/*` and `receipt.json` (SHA-256 of
//!    every dossier file and every input) in `--out`.
//!
//! Findings are data: the outcome is `accepted` whenever the dossier was
//! written, whatever it says.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use serde::Serialize;
use serde_json::{json, Value};

use crate::application::export_pool_op::{run_export_pool, ExportPoolConfig};
use crate::application::normal_forms_op::{audit_scan, CorpusSource, NormalFormsOptions};
use crate::application::sync_op::{run_sync, SyncConfig};
use crate::domain::audit::{
    bind_closure_with, ClosureBinding,
    dup_clusters, hubs, AttrFacts, judge_rows, replay_candidates, rev_index, trim_report, AuditDecl,
    request_id, DupCluster, Hub, RepFacts, ReplayCandidate, RequestContext, ReplayVerdict, TrimInputs, TrimReport,
    apply_rebuild, strip_ranges, RebuildOutcome, SourceRange, TRIM_REBUILT, TRIM_SCOPED,
    AUDIT_SCHEMA, STANDARD_AXIOMS,
};
use crate::domain::axiom_census::{run_census, CensusOptions, CensusReport};
use crate::infrastructure::export_runner::{export_records, kill_tree, own_process_group, query_final_env};
use crate::infrastructure::replay_runner::{run_nonce, run_replay, sha256_hex, verifier_sha256, ReplayConfig, ReplayRun};
use crate::infrastructure::sync_store::SyncStore;
use crate::outcome::{EngineError, EngineResult, MathematicalOutcome, RefusalReason};

pub const AUDIT_RECEIPT_SCHEMA: &str = "aleph_ir.audit-receipt/v1";

#[derive(Clone, Debug)]
pub struct ProjectInput {
    pub root: PathBuf,
    pub olean_root: PathBuf,
    pub exporter: PathBuf,
    pub sync_db: PathBuf,
    pub export_dir: PathBuf,
    pub jobs: usize,
    pub prefix: Option<String>,
    pub toolchain_libdir: Option<PathBuf>,
    pub timeout_s: u64,
    /// `lake` of the project's toolchain (review 1872 F6: the build check).
    pub lake: PathBuf,
}

#[derive(Clone, Debug)]
pub enum AuditInput {
    /// An existing export or corpus database. `whole_project` is the
    /// caller's statement that it covers the whole project (needed for the
    /// trim certificate).
    /// `single_environment` is the caller's statement that the records'
    /// attributes were queried with every project module loaded (one
    /// `--pairs` export of all modules); needed for the trim certificate.
    Corpus { source: CorpusSource, whole_project: bool, single_environment: bool },
    Project(ProjectInput),
}

#[derive(Clone, Debug)]
pub struct VerifyOptions {
    pub top: usize,
    pub max_members: usize,
    pub python: PathBuf,
    pub module_root: PathBuf,
    pub lean: Option<PathBuf>,
    pub extra_imports: Vec<String>,
    pub lean_path: Vec<PathBuf>,
    pub timeout_s: u64,
    /// Native exporter used to bind the replay environment to the exported
    /// records (review 1872 F1). Without it nothing is promoted.
    pub exporter: Option<PathBuf>,
}

#[derive(Clone, Debug)]
pub struct AuditConfig {
    pub input: AuditInput,
    pub out_dir: PathBuf,
    pub verify: Option<VerifyOptions>,
    pub cluster_limit: usize,
    pub census_limit: usize,
    pub hub_limit: usize,
    pub unreferenced_limit: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct InputFile {
    /// `file` (bytes as read) or `sqlite-snapshot` (review 1872 F4: the
    /// database materialized in one read transaction; `sha256` and `bytes`
    /// are the snapshot's, `snapshot` is where it was written).
    pub kind: String,
    pub path: String,
    pub sha256: String,
    pub bytes: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub snapshot: Option<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct ClusterOut {
    pub key: String,
    pub representative: String,
    pub members: Vec<String>,
    pub distinct_type_keys: usize,
    pub distinct_modules: usize,
    pub class: String,
    /// `replay-verified` (every other member promoted), `partly-verified`,
    /// or `syntactic-lead` (nothing promoted or not replayed).
    pub status: String,
    pub verdicts: Vec<ReplayVerdict>,
}

#[derive(Clone, Debug, Serialize)]
pub struct ReplaySection {
    pub status: String,
    pub top_clusters: usize,
    pub candidates: usize,
    pub promoted: usize,
    pub imports: Vec<String>,
    pub lean_path: Vec<String>,
    pub axiom_policy: Vec<String>,
    pub verifier_summary: Value,
    /// The replay environment's build, bound to the exported records.
    pub binding: ReplayBinding,
    /// Review 1872 F10: what every request id of this run is computed from;
    /// the ids are in `replay/candidates.json`. `None` when nothing was sent.
    pub request: Option<RequestContext>,
}

/// One loaded non-toolchain `.olean*` shard of the replay environment.
#[derive(Clone, Debug, Serialize)]
pub struct ArtifactPin {
    pub module: String,
    pub role: String,
    pub path: String,
    pub sha256: String,
}

/// Review 1872 F1. Before the verifier runs, every module it will import is
/// re-exported from the replay `LEAN_PATH`; each candidate's dependency
/// closure in that environment must equal the corpus records declaration by
/// declaration ([`decl_identity`]), every non-toolchain module the
/// environment loads must belong to the corpus, and the loaded shards are
/// pinned by SHA-256 and re-hashed after the verifier exits. A candidate is
/// sent to the verifier only when both closures bind.
#[derive(Clone, Debug, Default, Serialize)]
pub struct ReplayBinding {
    /// `not-run`, `bound` (every candidate bound), `partly-bound`,
    /// `mismatch` (no candidate bound), `unavailable`, or
    /// `changed-during-replay`.
    pub status: String,
    pub detail: String,
    pub scope: String,
    pub toolchain_libdir: String,
    pub compiler_identity: Value,
    pub toolchain_modules: usize,
    pub artifacts: Vec<ArtifactPin>,
    pub manifest_sha256: String,
    pub bound_pairs: usize,
    pub closures: Vec<ClosureBinding>,
    pub mismatches: Vec<String>,
    /// Modules whose replay shards are byte-identical to the corpus export's
    /// (their auxiliary declarations bind at artifact level, phase 10.1C).
    #[serde(default)]
    pub artifact_bound_modules: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct Question {
    pub id: String,
    pub question: String,
    pub status: String,
    pub answer: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct Dossier {
    pub schema: String,
    pub authority_effect: String,
    pub tool: String,
    pub input_mode: String,
    pub inputs: Vec<InputFile>,
    pub project: Value,
    pub corpus_whole: bool,
    pub corpus_whole_detail: String,
    pub declarations: usize,
    pub kind_counts: BTreeMap<String, usize>,
    pub modules: usize,
    pub questions: Vec<Question>,
    pub axiom_census: CensusReport,
    pub statement_keys: Value,
    pub exact_type_key_clusters: usize,
    pub clusters_total: usize,
    pub clusters: Vec<ClusterOut>,
    pub replay: ReplaySection,
    pub dependency_hubs: Vec<Hub>,
    pub dependency_lists_complete: bool,
    pub attribute_environment: Value,
    pub trim: TrimReport,
    pub non_claims: Vec<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct AuditSummary {
    pub schema: String,
    pub out_dir: String,
    pub receipt_sha256: String,
    pub files: BTreeMap<String, String>,
    pub declarations: usize,
    pub nonstandard_declarations: usize,
    pub clusters_total: usize,
    pub replay_status: String,
    pub replay_promoted: usize,
    pub trim_status: String,
    pub removable_duplicates: usize,
    pub corpus_whole: bool,
}

fn io(path: &Path, e: std::io::Error) -> EngineError {
    EngineError::new("io-error", format!("{}: {e}", path.display()))
}

/// Streamed: inputs may be far larger than the memory cap.
fn hash_file(path: &Path) -> Result<InputFile, EngineError> {
    use sha2::Digest;
    use std::io::Read;
    let mut f = fs::File::open(path).map_err(|e| io(path, e))?;
    let mut h = sha2::Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    let mut total = 0u64;
    loop {
        let n = f.read(&mut buf).map_err(|e| io(path, e))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
        total += n as u64;
    }
    let sha256: String = h.finalize().iter().map(|b| format!("{b:02x}")).collect();
    Ok(InputFile { kind: "file".into(), path: path.display().to_string(), sha256, bytes: total, snapshot: None })
}

fn write_atomic(path: &Path, bytes: &[u8]) -> Result<String, EngineError> {
    let tmp = path.with_extension("tmp-write");
    fs::write(&tmp, bytes).map_err(|e| io(&tmp, e))?;
    fs::rename(&tmp, path).map_err(|e| io(path, e))?;
    Ok(sha256_hex(bytes))
}

/// Carry a non-accepted outcome over to another payload type.
fn non_accepted<A, B>(o: MathematicalOutcome<A>) -> MathematicalOutcome<B> {
    match o {
        MathematicalOutcome::Accepted(_) => MathematicalOutcome::Refused(RefusalReason::new(
            "internal-accepted-misrouted",
            "an accepted outcome was routed as non-accepted",
        )),
        MathematicalOutcome::Obstructed(w) => MathematicalOutcome::Obstructed(w),
        MathematicalOutcome::Refused(r) => MathematicalOutcome::Refused(r),
        MathematicalOutcome::Unresolved(u) => MathematicalOutcome::Unresolved(u),
        MathematicalOutcome::BudgetExhausted(p) => MathematicalOutcome::BudgetExhausted(p),
    }
}

fn refused<T>(code: &str, detail: impl Into<String>) -> EngineResult<T> {
    Ok(MathematicalOutcome::Refused(RefusalReason::new(code, detail)))
}

/// Run `sync` and `export-pool`, then collect this output directory's done
/// shards (each re-hashed against its recorded SHA-256).
struct ProjectRun {
    shards: Vec<PathBuf>,
    summary: Value,
    whole: bool,
    detail: String,
    /// `(module, .olean)` of every exported module.
    pairs: Vec<(String, PathBuf)>,
}

enum BuildCheck {
    Stale(String),
    Unavailable(String),
}

/// `lake build --no-build +M1 +M2 ...` in the project root: exit 0 means Lake
/// found every listed module's build current for its source closure,
/// toolchain and options; exit 3 means some module needs a rebuild. Returns
/// the check record with the SHA-256 of each module's `.trace`.
fn lake_up_to_date(p: &ProjectInput, pairs: &[(String, PathBuf)]) -> Result<Value, BuildCheck> {
    if !["lakefile.toml", "lakefile.lean"].iter().any(|f| p.root.join(f).is_file()) {
        return Err(BuildCheck::Unavailable(format!(
            "{}: no lakefile, so no build trace binds the .olean files to the sources",
            p.root.display()
        )));
    }
    let mut cmd = std::process::Command::new(&p.lake);
    cmd.current_dir(&p.root).arg("build").arg("--no-build");
    for (m, _) in pairs {
        cmd.arg(format!("+{m}"));
    }
    cmd.env_remove("LEAN_PATH");
    let out = cmd
        .output()
        .map_err(|e| BuildCheck::Unavailable(format!("{} build --no-build: {e}", p.lake.display())))?;
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let tail: String = text.chars().rev().take(1200).collect::<Vec<_>>().into_iter().rev().collect();
    match out.status.code() {
        Some(0) => {}
        Some(3) => return Err(BuildCheck::Stale(format!("lake reports targets out of date: {tail}"))),
        _ => return Err(BuildCheck::Unavailable(format!("lake build --no-build exited with {}: {tail}", out.status))),
    }
    let mut traces = BTreeMap::new();
    for (m, olean) in pairs {
        let trace = olean.with_extension("trace");
        let digest = hash_file(&trace).map(|f| f.sha256).unwrap_or_else(|_| "absent".into());
        traces.insert(m.clone(), digest);
    }
    Ok(json!({"tool": "lake build --no-build", "lake": p.lake.display().to_string(),
              "modules": pairs.len(), "status": "current", "trace_sha256": traces}))
}

fn copy_tree(from: &Path, to: &Path, skip: &[PathBuf]) -> Result<(), String> {
    fs::create_dir_all(to).map_err(|e| format!("{}: {e}", to.display()))?;
    for entry in fs::read_dir(from).map_err(|e| format!("{}: {e}", from.display()))? {
        let entry = entry.map_err(|e| e.to_string())?;
        let src = entry.path();
        if skip.iter().any(|s| s == &src) {
            continue;
        }
        let dst = to.join(entry.file_name());
        let ty = entry.file_type().map_err(|e| e.to_string())?;
        if ty.is_dir() {
            copy_tree(&src, &dst, skip)?;
        } else if ty.is_file() {
            fs::copy(&src, &dst).map_err(|e| format!("{}: {e}", src.display()))?;
        }
    }
    Ok(())
}

/// Review 1872 F5: copy the project without its build output, remove every
/// candidate's source range, and run `lake build` there. Only exit 0 lets a
/// removal set be offered.
fn rebuild_without(
    root: &Path,
    lake: &Path,
    timeout_s: u64,
    out_dir: &Path,
    removals: &[(String, String, Value)],
) -> RebuildOutcome {
    let unavailable = |detail: String| RebuildOutcome {
        status: format!("unavailable:{detail}"),
        exit: None,
        detail: detail.clone(),
        record: json!({"status": "unavailable", "detail": detail, "exit": Value::Null}),
    };
    if !["lakefile.toml", "lakefile.lean"].iter().any(|f| root.join(f).is_file()) {
        return unavailable(format!("{}: no lakefile", root.display()));
    }
    // Resolved, so an --out inside the project is recognised and skipped by the
    // copy however it is spelled, and the packages link does not dangle.
    let (root, out_dir) = match (fs::canonicalize(root), fs::canonicalize(out_dir)) {
        (Ok(r), Ok(o)) => (r, o),
        (Err(e), _) => return unavailable(format!("{}: {e}", root.display())),
        (_, Err(e)) => return unavailable(format!("{}: {e}", out_dir.display())),
    };
    let mut by_file: BTreeMap<PathBuf, Vec<SourceRange>> = BTreeMap::new();
    for (name, module, range) in removals {
        let Some(r) = SourceRange::from_json(range) else {
            return unavailable(format!("{name}: the exporter gave no source range"));
        };
        let rel = PathBuf::from(format!("{}.lean", module.replace('.', "/")));
        if !root.join(&rel).is_file() {
            return unavailable(format!("{name}: source {} of module {module} not found", rel.display()));
        }
        by_file.entry(rel).or_default().push(r);
    }
    let work = out_dir.join("trim_rebuild");
    if work.exists() {
        if let Err(e) = fs::remove_dir_all(&work) {
            return unavailable(format!("{}: {e}", work.display()));
        }
    }
    let copy = work.join("project");
    let lake_dir = root.join(".lake");
    if let Err(e) = copy_tree(&root, &copy, &[lake_dir.clone(), out_dir.clone()]) {
        return unavailable(format!("copy failed: {e}"));
    }
    #[cfg(unix)]
    if lake_dir.join("packages").is_dir() {
        let _ = fs::create_dir_all(copy.join(".lake"));
        if let Err(e) = std::os::unix::fs::symlink(lake_dir.join("packages"), copy.join(".lake/packages")) {
            return unavailable(format!("link packages: {e}"));
        }
    }
    let mut edited = Vec::new();
    for (rel, ranges) in &by_file {
        let path = copy.join(rel);
        let text = match fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) => return unavailable(format!("{}: {e}", path.display())),
        };
        let stripped = match strip_ranges(&text, ranges) {
            Ok(t) => t,
            Err(e) => return unavailable(format!("{}: {e}", rel.display())),
        };
        if let Err(e) = fs::write(&path, stripped) {
            return unavailable(format!("{}: {e}", path.display()));
        }
        edited.push(json!({"file": rel.display().to_string(), "ranges_removed": ranges.len()}));
    }
    let log_path = work.join("lake_build.log");
    let log = match fs::File::create(&log_path) {
        Ok(f) => f,
        Err(e) => return unavailable(format!("{}: {e}", log_path.display())),
    };
    let log2 = match log.try_clone() {
        Ok(f) => f,
        Err(e) => return unavailable(e.to_string()),
    };
    let mut cmd = std::process::Command::new(lake);
    cmd.current_dir(&copy).arg("build").env_remove("LEAN_PATH");
    cmd.stdin(std::process::Stdio::null()).stdout(log).stderr(log2);
    own_process_group(&mut cmd);
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(e) => return unavailable(format!("{} build: {e}", lake.display())),
    };
    let deadline = std::time::Instant::now() + Duration::from_secs(timeout_s);
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if std::time::Instant::now() >= deadline => {
                kill_tree(&mut child);
                return unavailable(format!("lake build timed out after {timeout_s} s"));
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(100)),
            Err(e) => return unavailable(e.to_string()),
        }
    };
    let text = fs::read_to_string(&log_path).unwrap_or_default();
    let tail: String = text.chars().rev().take(1500).collect::<Vec<_>>().into_iter().rev().collect();
    let exit = status.code();
    let log_sha256 = sha256_hex(text.as_bytes());
    RebuildOutcome {
        status: "ran".into(),
        exit,
        detail: if exit == Some(0) { "clean rebuild succeeded".into() } else { format!("clean rebuild failed ({status}): {tail}") },
        record: json!({
            "status": "ran",
            "tool": "lake build (fresh copy without .lake/build)",
            "lake": lake.display().to_string(),
            "exit": exit,
            "edited_files": edited,
            "removed": removals.iter().map(|(n, m, _)| json!({"name": n, "module": m})).collect::<Vec<_>>(),
            "log_sha256": log_sha256,
            "log_tail": tail,
            "external_clients_checked": false,
        }),
    }
}

fn run_project(p: &ProjectInput) -> EngineResult<ProjectRun> {
    let sync = match run_sync(&SyncConfig {
        root: p.root.clone(),
        module_root: None,
        db: p.sync_db.clone(),
        jobs: Some(p.jobs),
        max_reads: None,
        verify_all: false,
        batch: 1024,
    })? {
        MathematicalOutcome::Accepted(r) => r,
        other => return Ok(non_accepted(other)),
    };
    let pool = match run_export_pool(&ExportPoolConfig {
        sync_db: p.sync_db.clone(),
        olean_root: p.olean_root.clone(),
        out_dir: p.export_dir.clone(),
        exporter: p.exporter.clone(),
        toolchain_libdir: p.toolchain_libdir.clone(),
        jobs: p.jobs,
        include_proofs: true,
        // Phase 10.1B: proofs travel as shared tables (the T100 proof of
        // 245 MB as a tree is 90 KB here); audit reads statements only.
        shared_exprs: true,
        max_decls: None,
        timeout_s: p.timeout_s,
        path_prefix: p.prefix.clone(),
        limit: None,
        retry_failed: true,
        verify_artifacts: false,
    })? {
        MathematicalOutcome::Accepted(r) => r,
        other => return Ok(non_accepted(other)),
    };
    let out_dir = fs::canonicalize(&p.export_dir).map_err(|e| io(&p.export_dir, e))?;
    let store = SyncStore::open(&p.sync_db)?;
    let mut jobs: Vec<_> = store.export_jobs()?.into_iter().collect();
    jobs.sort_by(|a, b| a.0.cmp(&b.0));
    let mut shards = Vec::new();
    let mut pairs = Vec::new();
    for (path, row) in &jobs {
        if row.state != "done" || Path::new(&row.out_dir) != out_dir {
            continue;
        }
        if let Some(prefix) = &p.prefix {
            if !path.starts_with(prefix.as_str()) {
                continue;
            }
        }
        let (Some(rel), Some(want)) = (&row.shard, &row.shard_sha256) else {
            return Err(EngineError::new("export-job-corrupt", format!("{path}: done without shard")));
        };
        let shard = out_dir.join(rel);
        let got = hash_file(&shard)?;
        if &got.sha256 != want {
            return Err(EngineError::new(
                "shard-digest-mismatch",
                format!("{}: recorded {want}, found {}", shard.display(), got.sha256),
            ));
        }
        shards.push(shard);
        pairs.push((row.module.clone(), crate::application::export_pool_op::olean_path(&p.olean_root, &row.module)));
    }
    // Review 1872 F6: the exported artifacts must be the current build of
    // the current sources. (1) Every exported module's `.olean` still has the
    // digest it had when its shard was exported. (2) Lake's own trace check
    // (`lake build --no-build +M...`: source hash, transitive imports,
    // toolchain, options) reports every exported module up to date.
    let mut stale: Vec<String> = Vec::new();
    for (path, row) in &jobs {
        if row.state != "done" || Path::new(&row.out_dir) != out_dir {
            continue;
        }
        if let Some(prefix) = &p.prefix {
            if !path.starts_with(prefix.as_str()) {
                continue;
            }
        }
        let olean = crate::application::export_pool_op::olean_path(&p.olean_root, &row.module);
        let now = hash_file(&olean).map(|f| f.sha256).unwrap_or_default();
        if row.olean_sha256.as_deref() != Some(now.as_str()) {
            stale.push(format!("{}: .olean differs from the one its shard was exported from", row.module));
        }
    }
    if !stale.is_empty() {
        return refused("build-not-current", stale.join("; "));
    }
    let build_check = match lake_up_to_date(p, &pairs) {
        Ok(v) => v,
        Err(BuildCheck::Stale(why)) => return refused("build-not-current", why),
        Err(BuildCheck::Unavailable(why)) => return refused("build-check-unavailable", why),
    };
    let failed: usize = pool.failed.values().sum();
    let mut gaps = Vec::new();
    if failed > 0 {
        gaps.push(format!("{failed} modules failed to export ({:?})", pool.failed));
    }
    if pool.pending_remaining > 0 {
        gaps.push(format!("{} modules pending", pool.pending_remaining));
    }
    if pool.artifact_missing > 0 {
        gaps.push(format!("{} modules without a built .olean", pool.artifact_missing));
    }
    if p.prefix.is_some() {
        gaps.push("--prefix restricts the corpus to part of the root".into());
    }
    if shards.is_empty() {
        gaps.push("no exported module".into());
    }
    let whole = gaps.is_empty();
    let detail = if whole {
        format!("every one of {} Lean modules under the root exported", pool.modules_considered)
    } else {
        gaps.join("; ")
    };
    let summary = json!({
        "root": sync.root,
        "sync_state_digest": sync.state_digest,
        "lean_files_seen": sync.lean_files_seen,
        "modules_considered": pool.modules_considered,
        "exported": pool.exported,
        "current_skipped": pool.current_skipped,
        "failed": pool.failed,
        "pending_remaining": pool.pending_remaining,
        "artifact_missing": pool.artifact_missing,
        "exporter_sha256": pool.exporter_sha256,
        "toolchain_digest": pool.toolchain_digest,
        "settings": pool.settings,
        "export_dir": pool.out_dir,
        "shards": shards.len(),
        "build_check": build_check,
    });
    Ok(MathematicalOutcome::Accepted(ProjectRun { shards, summary, whole, detail, pairs }))
}

fn lean_libdir(lean: Option<&PathBuf>) -> Result<PathBuf, String> {
    let bin = lean.cloned().unwrap_or_else(|| PathBuf::from("lean"));
    let out = std::process::Command::new(&bin)
        .arg("--print-libdir")
        .output()
        .map_err(|e| format!("{} --print-libdir: {e}", bin.display()))?;
    if !out.status.success() {
        return Err(format!("{} --print-libdir exited with {}", bin.display(), out.status));
    }
    let text = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    fs::canonicalize(&text).map_err(|e| format!("{text}: {e}"))
}

/// `(pins of non-toolchain loaded shards, toolchain module count, compiler identity)`.
fn pins_of(receipts: &[Value], libdir: &Path) -> Result<(Vec<ArtifactPin>, BTreeSet<String>, Value), String> {
    let mut pins: BTreeMap<(String, String), ArtifactPin> = BTreeMap::new();
    let mut toolchain: BTreeSet<String> = BTreeSet::new();
    let mut compiler = Value::Null;
    for r in receipts {
        if compiler.is_null() {
            compiler = r.get("compiler_identity").cloned().unwrap_or(Value::Null);
        }
        let arts = r
            .pointer("/provenance/artifacts")
            .and_then(Value::as_array)
            .ok_or("export receipt without provenance artifacts")?;
        for a in arts {
            let get = |k: &str| a.get(k).and_then(Value::as_str).unwrap_or("").to_owned();
            if a.get("exists").and_then(Value::as_bool) != Some(true) {
                continue;
            }
            let (module, role, path) = (get("module"), get("role"), get("path"));
            let real = fs::canonicalize(&path).map_err(|e| format!("{path}: {e}"))?;
            if real.starts_with(libdir) {
                toolchain.insert(module);
                continue;
            }
            let sha = get("sha256");
            if sha.len() != 64 {
                return Err(format!("{module} {role}: shard not hashed ({})", get("hash_status")));
            }
            let pin = ArtifactPin { module: module.clone(), role: role.clone(), path: real.display().to_string(), sha256: sha };
            if let Some(old) = pins.get(&(module.clone(), role.clone())) {
                if old.sha256 != pin.sha256 || old.path != pin.path {
                    return Err(format!("{module} {role}: two different shards in one environment"));
                }
            }
            pins.insert((module, role), pin);
        }
    }
    Ok((pins.into_values().collect(), toolchain, compiler))
}

/// Review 1872 F1: bind the replay environment to the exported records.
/// Returns the binding and the candidate pairs that may be replayed.
/// `(module, role) -> sha256` of the shards each corpus shard's export
/// receipt names for its own module (project mode); empty without receipts.
fn corpus_artifacts(shards: &[PathBuf]) -> BTreeMap<String, BTreeMap<String, String>> {
    let mut out: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();
    for s in shards {
        let rp = crate::infrastructure::export_runner::receipt_path_of(s);
        let Ok(text) = fs::read_to_string(&rp) else { continue };
        let Ok(r) = serde_json::from_str::<Value>(&text) else { continue };
        let Some(me) = r.get("module_identity").and_then(Value::as_str) else { continue };
        let Some(arts) = r.pointer("/provenance/artifacts").and_then(Value::as_array) else { continue };
        for a in arts {
            let get = |k: &str| a.get(k).and_then(Value::as_str).unwrap_or("");
            if get("module") == me && get("hash_status") == "hashed" && get("sha256").len() == 64 {
                out.entry(me.to_owned()).or_default().insert(get("role").to_owned(), get("sha256").to_owned());
            }
        }
    }
    out
}

fn bind_replay(
    v: &VerifyOptions,
    lean_path: &[PathBuf],
    cands: &[ReplayCandidate],
    decls: &[AuditDecl],
    scratch: &Path,
    corpus_arts: &BTreeMap<String, BTreeMap<String, String>>,
) -> (ReplayBinding, BTreeSet<(String, String)>) {
    let mut b = ReplayBinding {
        status: "unavailable".into(),
        scope: "each candidate's dependency closure in the replay environment, compared declaration by declaration with the corpus records (kind, universe count, safety, type, and value and constructor data for non-theorems); toolchain constants are bound by the toolchain directory and compiler identity only".into(),
        ..ReplayBinding::default()
    };
    let none = BTreeSet::new();
    let Some(exporter) = &v.exporter else {
        b.detail = "no --exporter: the replay environment cannot be bound to the exported records, so nothing is promoted".into();
        return (b, none);
    };
    let libdir = match lean_libdir(v.lean.as_ref()) {
        Ok(d) => d,
        Err(e) => {
            b.detail = e;
            return (b, none);
        }
    };
    b.toolchain_libdir = libdir.display().to_string();
    let by_name: BTreeMap<&str, &AuditDecl> = decls.iter().map(|d| (d.name.as_str(), d)).collect();
    let mut cand_modules: BTreeSet<String> = BTreeSet::new();
    for c in cands {
        for n in [&c.left, &c.right] {
            if let Some(d) = by_name.get(n.as_str()) {
                cand_modules.insert(d.module.clone());
            }
        }
    }
    let resolve = |m: &str| -> Option<PathBuf> {
        lean_path
            .iter()
            .map(|dir| crate::application::export_pool_op::olean_path(dir, m))
            .find(|p| p.is_file())
    };
    let mut pairs = Vec::new();
    for m in &cand_modules {
        match resolve(m) {
            Some(p) => pairs.push((m.clone(), p)),
            None => {
                b.detail = format!("module {m} has no .olean on the replay lean path");
                return (b, none);
            }
        }
    }
    let lp: Vec<String> = lean_path.iter().map(|p| p.display().to_string()).collect();
    let lp = lp.join(":");
    // Phase 10.1C: the binding compares decl identities, which never include a
    // theorem's proof, so it exports statements and non-theorem values only,
    // as shared tables. (Before: every loaded module with every proof as a
    // tree, 861 MB on T100, all held in memory.)
    let flags = ["--include-internal", "--shared-exprs", "--hash-all-loaded"];
    let timeout = Duration::from_secs(v.timeout_s);
    let first = match export_records(exporter, &lp, &flags, &pairs, scratch, "binding_candidates", timeout) {
        Ok(s) => s,
        Err(e) => {
            b.detail = e;
            return (b, none);
        }
    };
    let (pins, toolchain, compiler) = match pins_of(&first.receipts, &libdir) {
        Ok(x) => x,
        Err(e) => {
            b.detail = e;
            return (b, none);
        }
    };
    let mut records = first.records;
    let loaded: BTreeSet<String> = pins.iter().map(|p| p.module.clone()).collect();
    let rest: Vec<(String, PathBuf)> = pins
        .iter()
        .filter(|p| p.role == "olean" && !cand_modules.contains(&p.module))
        .map(|p| (p.module.clone(), PathBuf::from(&p.path)))
        .collect();
    if !rest.is_empty() {
        match export_records(exporter, &lp, &flags[..2], &rest, scratch, "binding_upstream", timeout) {
            Ok(s) => records.extend(s.records),
            Err(e) => {
                b.detail = e;
                return (b, none);
            }
        }
    }
    b.compiler_identity = compiler;
    b.toolchain_modules = toolchain.len();
    b.artifacts = pins;
    b.manifest_sha256 = sha256_hex(
        serde_json::to_string(&json!({"toolchain_libdir": b.toolchain_libdir, "compiler": b.compiler_identity,
            "artifacts": b.artifacts})).unwrap_or_default().as_bytes(),
    );
    let corpus_modules: BTreeSet<&str> = decls.iter().map(|d| d.module.as_str()).collect();
    let outside: Vec<&String> = loaded.iter().filter(|m| !corpus_modules.contains(m.as_str())).collect();
    for m in &outside {
        b.mismatches.push(format!("module {m}: loaded by the replay environment but not in the audited corpus"));
    }
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for d in decls {
        *counts.entry(d.name.as_str()).or_default() += 1;
    }
    let corpus: BTreeMap<&str, Option<String>> = decls
        .iter()
        .map(|d| (d.name.as_str(), if counts[d.name.as_str()] == 1 { d.identity.clone() } else { None }))
        .collect();
    let mut fresh: BTreeMap<String, Value> = BTreeMap::new();
    let mut dup_fresh = BTreeSet::new();
    for r in records {
        if let Some(n) = r.get("name").and_then(Value::as_str).map(str::to_owned) {
            if fresh.insert(n.clone(), r).is_some() {
                dup_fresh.insert(n);
            }
        }
    }
    for n in &dup_fresh {
        b.mismatches.push(format!("{n}: exported twice from the replay environment"));
    }
    // Modules whose replay shards equal the corpus export's shards, role by
    // role (every hashed corpus shard pinned with the same digest, and no
    // replay shard of that module the corpus did not hash).
    let mut replay_arts: BTreeMap<&str, BTreeMap<&str, &str>> = BTreeMap::new();
    for p in &b.artifacts {
        replay_arts.entry(p.module.as_str()).or_default().insert(p.role.as_str(), p.sha256.as_str());
    }
    let artifact_bound: BTreeSet<String> = corpus_arts
        .iter()
        .filter(|(m, want)| {
            replay_arts.get(m.as_str()).is_some_and(|got| {
                !want.is_empty()
                    && got.len() == want.len()
                    && want.iter().all(|(role, sha)| got.get(role.as_str()) == Some(&sha.as_str()))
            })
        })
        .map(|(m, _)| m.clone())
        .collect();
    b.artifact_bound_modules = artifact_bound.len();
    let mut ok_names: BTreeSet<String> = BTreeSet::new();
    let names: BTreeSet<&String> = cands.iter().flat_map(|c| [&c.left, &c.right]).collect();
    for n in names {
        let cb = bind_closure_with(n, &corpus, &fresh, &artifact_bound);
        if cb.mismatches.is_empty() {
            ok_names.insert(n.clone());
        }
        for m in &cb.mismatches {
            let line = format!("closure of {n}: {m}");
            if !b.mismatches.contains(&line) {
                b.mismatches.push(line);
            }
        }
        b.closures.push(cb);
    }
    let global_ok = outside.is_empty() && dup_fresh.is_empty();
    let bound: BTreeSet<(String, String)> = if global_ok {
        cands
            .iter()
            .filter(|c| ok_names.contains(&c.left) && ok_names.contains(&c.right))
            .map(|c| (c.left.clone(), c.right.clone()))
            .collect()
    } else {
        BTreeSet::new()
    };
    b.bound_pairs = bound.len();
    b.status = if bound.len() == cands.len() {
        "bound"
    } else if bound.is_empty() {
        "mismatch"
    } else {
        "partly-bound"
    }
    .into();
    b.detail = format!("{} of {} candidate pairs bound; {} non-toolchain shards pinned", bound.len(), cands.len(), b.artifacts.len());
    (b, bound)
}

/// Re-hash the pinned shards after the verifier exited.
fn fence_pins(pins: &[ArtifactPin]) -> Result<(), String> {
    for p in pins {
        let got = hash_file(Path::new(&p.path)).map_err(|e| e.detail)?;
        if got.sha256 != p.sha256 {
            return Err(format!("{} {} changed while the verifier ran", p.module, p.role));
        }
    }
    Ok(())
}

pub fn run_audit(cfg: &AuditConfig) -> EngineResult<AuditSummary> {
    fs::create_dir_all(&cfg.out_dir).map_err(|e| io(&cfg.out_dir, e))?;
    // A failed run must not leave an earlier dossier looking current.
    for name in ["receipt.json", "audit.json", "audit.md"] {
        let p = cfg.out_dir.join(name);
        if p.exists() {
            fs::remove_file(&p).map_err(|e| io(&p, e))?;
        }
    }
    let replay_dir = cfg.out_dir.join("replay");
    if replay_dir.exists() {
        fs::remove_dir_all(&replay_dir).map_err(|e| io(&replay_dir, e))?;
    }
    let mut final_env: Option<(Vec<(String, PathBuf)>, PathBuf, u64)> = None;
    let mut rebuild_project: Option<(PathBuf, PathBuf, u64)> = None;
    let mut attributes_final = false;
    let mut attributes_detail = String::new();
    let (source, project, corpus_whole, corpus_whole_detail, mode, lean_path_default) =
        match &cfg.input {
            AuditInput::Corpus { source, whole_project, single_environment } => {
                let detail = if *whole_project {
                    "caller states the export covers the whole project (--whole-project)".to_owned()
                } else {
                    "caller-supplied export; coverage of the project unknown (pass --whole-project to assert it)".to_owned()
                };
                attributes_final = *single_environment;
                attributes_detail = if *single_environment {
                    "caller states the attributes were queried with every module loaded (--single-environment)".into()
                } else {
                    "caller-supplied export: attributes may come from per-module environments, where an attribute added in a later module is not visible (pass --single-environment to assert otherwise, or use --project)".into()
                };
                let mode = match source {
                    CorpusSource::Db(_) => "db",
                    CorpusSource::Jsonl(_) => "jsonl",
                };
                (source.clone(), Value::Null, *whole_project, detail, mode, Vec::new())
            }
            AuditInput::Project(p) => match run_project(p)? {
                MathematicalOutcome::Accepted(run) => {
                    // Phase 10.1A: a module the memory cap stopped is a
                    // resource refusal for the whole run, never a smaller
                    // corpus reported as accepted (at 512M, 72 of 124
                    // modules were cap-stopped and the audit "succeeded"
                    // with 148 clusters instead of 701).
                    let capped = run.summary.pointer("/failed/exporter-memory-cap").and_then(Value::as_u64).unwrap_or(0);
                    if capped > 0 {
                        return refused(
                            crate::infrastructure::memory_cap::REFUSAL_CODE,
                            format!("{capped} modules stopped by the memory cap ({}); raise --max-memory or export them separately", run.detail),
                        );
                    }
                    if run.shards.is_empty() {
                        return refused("no-exported-modules", run.detail);
                    }
                    final_env = Some((run.pairs, p.exporter.clone(), p.timeout_s));
                    rebuild_project = Some((p.root.clone(), p.lake.clone(), p.timeout_s));
                    (CorpusSource::Jsonl(run.shards), run.summary, run.whole, run.detail, "project", vec![p.olean_root.clone()])
                }
                other => return Ok(non_accepted(other)),
            },
        };
    // Review 1872 F4: a database is audited through a snapshot materialized
    // in one read transaction; the scan reads that copy, and the receipt
    // binds its digest.
    let (source, db_input) = match source {
        CorpusSource::Db(p) => {
            let snap = cfg.out_dir.join("input.snapshot.sqlite");
            for suffix in ["", "-wal", "-shm", "-journal"] {
                let q = PathBuf::from(format!("{}{suffix}", snap.display()));
                if q.exists() {
                    fs::remove_file(&q).map_err(|e| io(&q, e))?;
                }
            }
            let store = crate::infrastructure::store::CorpusStore::open_readonly(&p)?;
            store.snapshot_into(&snap)?;
            drop(store);
            let mut f = hash_file(&snap)?;
            f.kind = "sqlite-snapshot".into();
            f.path = p.display().to_string();
            f.snapshot = Some(snap.display().to_string());
            (CorpusSource::Db(snap), Some(f))
        }
        other => (other, None),
    };
    let input_paths: Vec<PathBuf> = match &source {
        CorpusSource::Db(p) => vec![p.clone()],
        CorpusSource::Jsonl(v) => v.clone(),
    };
    let inputs: Vec<InputFile> = match &db_input {
        Some(f) => vec![f.clone()],
        None => input_paths.iter().map(|p| hash_file(p)).collect::<Result<_, _>>()?,
    };

    let scan = match audit_scan(
        &source,
        &NormalFormsOptions { min_cluster: 2, limit: cfg.cluster_limit, member_limit: 20 },
    )? {
        MathematicalOutcome::Accepted(s) => s,
        other => return Ok(non_accepted(other)),
    };
    // Inputs must be the bytes that were hashed.
    for (p, before) in input_paths.iter().zip(&inputs) {
        if hash_file(p)?.sha256 != before.sha256 {
            return Err(EngineError::new(
                "input-changed-during-audit",
                format!("{} changed while the audit read it", p.display()),
            ));
        }
    }

    // Full census for the decisions; the dossier keeps the first
    // `census_limit` flagged entries.
    let mut census = run_census(
        &scan.census_inputs,
        &CensusOptions { limit: usize::MAX, witness_max_nodes: 100_000 },
    );
    let nonstandard: BTreeSet<String> = census.flagged.iter().map(|e| e.name.clone()).collect();
    if census.flagged.len() > cfg.census_limit {
        census.flagged.truncate(cfg.census_limit);
        census.flagged_truncated = true;
    }
    let decls = &scan.decls;
    let rev = rev_index(decls);
    let clean = |n: &str| !nonstandard.contains(n);
    let clusters = dup_clusters(decls, &rev, &RepFacts { clean: &clean });
    let by_name: BTreeMap<&str, &AuditDecl> = decls.iter().map(|d| (d.name.as_str(), d)).collect();

    // Replay.
    let mut replay = ReplaySection {
        status: "not-requested".into(),
        top_clusters: 0,
        candidates: 0,
        promoted: 0,
        imports: Vec::new(),
        lean_path: Vec::new(),
        axiom_policy: STANDARD_AXIOMS.iter().map(|s| (*s).to_owned()).collect(),
        verifier_summary: Value::Null,
        binding: ReplayBinding::default(),
        request: None,
    };
    let mut cands: Vec<ReplayCandidate> = Vec::new();
    let mut rows: Option<Vec<Value>> = None;
    let mut bound: BTreeSet<(String, String)> = BTreeSet::new();
    replay.binding.status = "not-run".into();
    if let Some(v) = &cfg.verify {
        cands = replay_candidates(&clusters, &by_name, v.top, v.max_members);
        replay.top_clusters = v.top.min(clusters.len());
        replay.candidates = cands.len();
        let mut lean_path = lean_path_default.clone();
        lean_path.extend(v.lean_path.iter().cloned());
        replay.lean_path = lean_path.iter().map(|p| p.display().to_string()).collect();
        if cands.is_empty() {
            replay.status = "ran:no-candidates".into();
            rows = Some(Vec::new());
        } else {
            // Project mode only: there the shards and their receipts were
            // written by this run's export pool (shard and receipt SHA-256
            // bound in its sync store); a caller's JSONL carries no such tie.
            let corpus_arts = match &source {
                CorpusSource::Jsonl(files) if mode == "project" => corpus_artifacts(files),
                _ => BTreeMap::new(),
            };
            let (binding, ok) = bind_replay(v, &lean_path, &cands, decls, &replay_dir.join("binding"), &corpus_arts);
            replay.binding = binding;
            bound = ok;
            let is_bound = |c: &ReplayCandidate| bound.contains(&(c.left.clone(), c.right.clone()));
            let mut imports: BTreeSet<String> = v.extra_imports.iter().cloned().collect();
            for c in cands.iter().filter(|c| is_bound(c)) {
                for n in [&c.left, &c.right] {
                    if let Some(d) = by_name.get(n.as_str()) {
                        if !d.module.is_empty() {
                            imports.insert(d.module.clone());
                        }
                    }
                }
            }
            replay.imports = imports.iter().cloned().collect();
            let nonce = run_nonce();
            if !cands.iter().any(is_bound) {
                replay.status = format!("refused:replay-binding-{}", replay.binding.status);
                rows = Some(Vec::new());
            } else if let Err(e) = nonce {
                replay.status = format!("unavailable: {e}");
            } else {
                let ctx = RequestContext {
                    nonce: nonce.unwrap_or_default(),
                    binding_manifest_sha256: replay.binding.manifest_sha256.clone(),
                    input_sha256: inputs.iter().map(|i| i.sha256.clone()).collect(),
                    imports: replay.imports.clone(),
                    axiom_policy: replay.axiom_policy.clone(),
                    verifier_sha256: verifier_sha256(&v.module_root),
                };
                for c in cands.iter_mut().filter(|c| bound.contains(&(c.left.clone(), c.right.clone()))) {
                    c.request_id = request_id(&ctx, c);
                }
                replay.request = Some(ctx);
                let payload: Vec<Value> = cands
                    .iter()
                    .filter(|c| !c.request_id.is_empty())
                    .map(|c| {
                        json!({"request_id": c.request_id, "left": c.left, "right": c.right,
                               "left_universe_count": c.left_universe_count,
                               "right_universe_count": c.right_universe_count})
                    })
                    .collect();
                let run = run_replay(
                    &ReplayConfig {
                        python: v.python.clone(),
                        module_root: v.module_root.clone(),
                        lean: v.lean.clone(),
                        imports: replay.imports.clone(),
                        lean_path,
                        workdir: replay_dir.clone(),
                        timeout: Duration::from_secs(v.timeout_s),
                    },
                    &Value::Array(payload),
                );
                match run {
                    ReplayRun::Ran { rows: r, summary, .. } => {
                        replay.verifier_summary = summary;
                        match fence_pins(&replay.binding.artifacts) {
                            Ok(()) => {
                                replay.status = "ran".into();
                                rows = Some(r);
                            }
                            Err(e) => {
                                replay.binding.status = "changed-during-replay".into();
                                replay.binding.detail = e;
                                replay.status = "refused:replay-binding-changed-during-replay".into();
                                bound.clear();
                                rows = Some(Vec::new());
                            }
                        }
                    }
                    ReplayRun::Unavailable(why) => {
                        replay.status = format!("unavailable: {why}");
                    }
                }
            }
        }
    }
    let mut verdicts = judge_rows(&cands, rows.as_deref());
    for v in verdicts.iter_mut() {
        if !bound.contains(&(v.left.clone(), v.right.clone())) && cfg.verify.is_some() {
            v.promoted = false;
            v.class = "not-replayed".into();
            v.row_index = None;
            v.reason = format!("replay build binding {}: not sent to the verifier", replay.binding.status);
        }
    }
    replay.promoted = verdicts.iter().filter(|v| v.promoted).count();

    let mut cluster_out: Vec<ClusterOut> = Vec::new();
    for c in clusters.iter().take(cfg.cluster_limit) {
        cluster_out.push(cluster_view(c, &verdicts));
    }
    // Attributes of every possible removal, re-queried in one environment
    // that loads every exported module (project mode).
    let mut attr_changes: Vec<Value> = Vec::new();
    let mut decls_final: Vec<AuditDecl> = decls.clone();
    let mut rev_final = rev.clone();
    let mut hidden_refs: Vec<Value> = Vec::new();
    let mut ranges: BTreeMap<String, (String, Value)> = BTreeMap::new();
    if let Some((pairs, exporter, timeout_s)) = &final_env {
        let mut wanted: BTreeSet<String> = verdicts.iter().filter(|v| v.promoted).map(|v| v.right.clone()).collect();
        for d in decls.iter().filter(|d| d.kind == "theorem" && rev.count(&d.name) == 0) {
            wanted.insert(d.name.clone());
        }
        let lean_path: Vec<String> = lean_path_default.iter().map(|p| p.display().to_string()).collect();
        match query_final_env(
            exporter,
            &lean_path.join(":"),
            pairs,
            &wanted,
            &cfg.out_dir,
            Duration::from_secs(*timeout_s),
        ) {
            Ok((found, records, reused)) => {
                attributes_final = true;
                attributes_detail = format!(
                    "attributes and references of {} possible removals re-read from one export of all {} modules in one environment ({} records, private and auxiliary declarations included){}",
                    wanted.len(),
                    pairs.len(),
                    records,
                    if reused { "; export reused: exporter, LEAN_PATH and every olean unchanged since the last pass" } else { "" }
                );
                for d in decls_final.iter_mut().filter(|d| wanted.contains(&d.name)) {
                    let facts = found.get(&d.name);
                    let fresh = match facts.filter(|f| !f.attributes.is_null()) {
                        Some(f) => AttrFacts::from_record(&json!({"attributes": f.attributes})),
                        None => AttrFacts { status: "final-environment-missing".into(), ..AttrFacts::default() },
                    };
                    if fresh.status != d.attrs.status || fresh.elaboration != d.attrs.elaboration {
                        attr_changes.push(json!({"name": d.name, "per_module": d.attrs.elaboration,
                            "final_environment": fresh.elaboration, "final_status": fresh.status}));
                    }
                    d.attrs = fresh;
                    if let Some(f) = facts {
                        ranges.insert(d.name.clone(), (f.module.clone(), f.range.clone()));
                        let known = rev.reverse.get(&d.name).cloned().unwrap_or_default();
                        let hidden: Vec<String> =
                            f.referenced_by.iter().filter(|r| !known.contains(*r)).cloned().collect();
                        if !hidden.is_empty() {
                            hidden_refs.push(json!({"name": d.name, "referenced_by": hidden}));
                            rev_final.reverse.entry(d.name.clone()).or_default().extend(hidden);
                        }
                    }
                }
            }
            Err(e) => {
                attributes_final = false;
                attributes_detail = format!("final-environment pass failed: {e}");
            }
        }
    }
    let attribute_environment = json!({
        "final": attributes_final,
        "detail": attributes_detail,
        "changed_from_per_module_export": attr_changes,
        "references_outside_default_export": hidden_refs,
    });
    let decls = &decls_final;
    let mut trim = trim_report(&TrimInputs {
        decls,
        rev: &rev_final,
        clusters: &clusters,
        verdicts: &verdicts,
        corpus_whole,
        corpus_whole_detail: corpus_whole_detail.clone(),
        attributes_final,
        attributes_detail: attributes_detail.clone(),
        unreferenced_limit: cfg.unreferenced_limit,
    });
    if trim.status == TRIM_SCOPED {
        if trim.removable_duplicates.is_empty() {
            trim.rebuild = json!({"status": "not-run", "detail": "no removal candidates"});
        } else if let Some((root, lake, timeout_s)) = &rebuild_project {
            let removals: Vec<(String, String, Value)> = trim
                .removable_duplicates
                .iter()
                .map(|c| {
                    let (m, r) = ranges.get(&c.name).cloned().unwrap_or((c.module.clone(), Value::Null));
                    (c.name.clone(), m, r)
                })
                .collect();
            let outcome = rebuild_without(root, lake, *timeout_s, &cfg.out_dir, &removals);
            apply_rebuild(&mut trim, &outcome);
        } else {
            trim.rebuild = json!({"status": "not-run",
                "detail": "corpus input has no project to rebuild; the removals are scoped candidates only"});
        }
    }
    let mut kind_counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut modules: BTreeSet<&str> = BTreeSet::new();
    for d in decls {
        *kind_counts.entry(d.kind.clone()).or_default() += 1;
        modules.insert(d.module.as_str());
    }
    let exact_type_key_clusters = {
        let mut by: BTreeMap<&str, usize> = BTreeMap::new();
        for d in decls {
            if let Some(t) = &d.type_key {
                *by.entry(t.as_str()).or_default() += 1;
            }
        }
        by.values().filter(|&&n| n >= 2).count()
    };
    let nf = &scan.normal_forms;
    let statement_keys = json!({
        "l2a_version": nf.l2a_version,
        "l2b_version": nf.l2b_version,
        "normalized": nf.normalized,
        "refused": nf.refused,
        "refusal_counts": nf.refusal_counts,
        "l2a_clusters_total": nf.l2a_clusters_total,
        "l2a_clusters_beyond_type_key": nf.l2a_clusters_beyond_type_key,
        "l2b_leads_total": nf.l2b_leads_total,
        "l2b_leads": nf.l2b_leads,
        "class_evidence": nf.class_evidence,
    });
    let hub_list = hubs(decls, &rev, cfg.hub_limit);
    let questions = answer_questions(&census, &clusters, &replay, &trim, decls.len(), corpus_whole);
    let dossier = Dossier {
        schema: AUDIT_SCHEMA.into(),
        authority_effect: crate::outcome::AUTHORITY_EFFECT.into(),
        tool: format!("aleph-ir {}", env!("CARGO_PKG_VERSION")),
        input_mode: mode.into(),
        inputs: inputs.clone(),
        project,
        corpus_whole,
        corpus_whole_detail,
        declarations: decls.len(),
        kind_counts,
        modules: modules.len(),
        questions,
        axiom_census: census,
        statement_keys,
        exact_type_key_clusters,
        clusters_total: clusters.len(),
        clusters: cluster_out,
        replay,
        dependency_hubs: hub_list,
        dependency_lists_complete: rev.complete,
        attribute_environment,
        trim,
        non_claims: non_claims(),
    };

    // Write the dossier and the receipt.
    let mut files: BTreeMap<String, String> = BTreeMap::new();
    let json_bytes = serde_json::to_vec_pretty(&dossier)
        .map_err(|e| EngineError::new("serialization-error", e.to_string()))?;
    files.insert("audit.json".into(), write_atomic(&cfg.out_dir.join("audit.json"), &json_bytes)?);
    let md = render_markdown(&dossier);
    files.insert("audit.md".into(), write_atomic(&cfg.out_dir.join("audit.md"), md.as_bytes())?);
    if replay_dir.is_dir() {
        for name in ["candidates.json", "rows.json", "verifier.log"] {
            let p = replay_dir.join(name);
            if p.is_file() {
                files.insert(format!("replay/{name}"), hash_file(&p)?.sha256);
            }
        }
    }
    let receipt = json!({
        "schema": AUDIT_RECEIPT_SCHEMA,
        "authority_effect": crate::outcome::AUTHORITY_EFFECT,
        "dossier_schema": AUDIT_SCHEMA,
        "hash_alg": "sha256",
        "files": files,
        "inputs": inputs,
        "integrity_only": "SHA-256 binds the dossier files to these inputs; nothing is signed",
    });
    let receipt_bytes = serde_json::to_vec_pretty(&receipt)
        .map_err(|e| EngineError::new("serialization-error", e.to_string()))?;
    let receipt_sha = write_atomic(&cfg.out_dir.join("receipt.json"), &receipt_bytes)?;
    Ok(MathematicalOutcome::Accepted(AuditSummary {
        schema: AUDIT_SCHEMA.into(),
        out_dir: cfg.out_dir.display().to_string(),
        receipt_sha256: receipt_sha,
        files,
        declarations: dossier.declarations,
        nonstandard_declarations: nonstandard.len(),
        clusters_total: dossier.clusters_total,
        replay_status: dossier.replay.status.clone(),
        replay_promoted: dossier.replay.promoted,
        trim_status: dossier.trim.status.clone(),
        removable_duplicates: dossier.trim.removable_duplicates.len(),
        corpus_whole: dossier.corpus_whole,
    }))
}

fn cluster_view(c: &DupCluster, verdicts: &[ReplayVerdict]) -> ClusterOut {
    let mine: Vec<ReplayVerdict> = verdicts
        .iter()
        .filter(|v| v.left == c.representative && c.members.contains(&v.right))
        .cloned()
        .collect();
    let others = c.members.len() - 1;
    let promoted = mine.iter().filter(|v| v.promoted).count();
    let status = if promoted == others && others > 0 {
        "replay-verified"
    } else if promoted > 0 {
        "partly-verified"
    } else {
        "syntactic-lead"
    };
    ClusterOut {
        class: c.class.clone(),
        key: c.key.clone(),
        representative: c.representative.clone(),
        members: c.members.clone(),
        distinct_type_keys: c.distinct_type_keys,
        distinct_modules: c.distinct_modules,
        status: status.into(),
        verdicts: mine,
    }
}

fn answer_questions(
    census: &CensusReport,
    clusters: &[DupCluster],
    replay: &ReplaySection,
    trim: &TrimReport,
    decls: usize,
    whole: bool,
) -> Vec<Question> {
    let q = |id: &str, question: &str, status: &str, answer: String| Question {
        id: id.into(),
        question: question.into(),
        status: status.into(),
        answer,
    };
    let nonstd = census.axiom_status_counts.get("nonstandard").copied().unwrap_or(0);
    let incomplete = census.axiom_status_counts.get("incomplete").copied().unwrap_or(0);
    vec![
        q("Q1", "What mathematics is actually present?", "partial",
          format!("{decls} declarations exported (kind counts and modules in this dossier); no semantic taxonomy")),
        q("Q2", "Which results have been repeatedly rediscovered?", "answered",
          format!("{} statement clusters (equal up to universe renaming and level algebra); {} replay-promoted duplicate pairs", clusters.len(), replay.promoted)),
        q("Q3", "Which constructions are genuinely distinct?", "not-answered",
          "distinct keys do not prove distinct statements; no countermodel search in v1".into()),
        q("Q4", "Which results depend on additional axioms or admitted proofs?", "answered",
          format!("{nonstd} declarations reach a non-standard axiom (sorry, native_decide, trust-compiler or custom); {incomplete} are incomplete (never reported clean)")),
        q("Q5", "Which claims have been independently verified?", if replay.status == "ran" { "partial" } else { "not-answered" },
          format!("replay {}: {} of {} candidate pairs promoted by the Lean verifier", replay.status, replay.promoted, replay.candidates)),
        q("Q6", "Which general constructions subsume hundreds of special cases?", "not-answered",
          "no subsumption search in v1 (TARGET 009)".into()),
        q("Q7", "What can be removed after a clean rebuild without it?", if trim.status == TRIM_REBUILT { "answered" } else { "refused" },
          format!("trim {}: {} redundant duplicates offered for removal (scoped to this project; a breaking change to its public interface); {} unreferenced theorems listed (not claimed removable){}",
                  trim.status, trim.removable_duplicates.len(), trim.unreferenced_theorems_total,
                  if whole { "" } else { "; corpus not known to be the whole project" })),
        q("Q8", "What evidence supports every conclusion?", "answered",
          "receipt.json binds audit.json, audit.md, the replay files and every input by SHA-256; each flagged declaration carries a dependency witness path; each removal carries its dependency facts, replay row index and the clean-rebuild record".into()),
    ]
}

fn non_claims() -> Vec<String> {
    vec![
        "Statement clusters are equal L2a keys: equal statements up to universe renaming and level algebra; they are syntactic leads for duplicate declarations until replayed.".into(),
        "A replay-promoted pair means Lean accepted `@rep = @member := rfl` with only propext, Quot.sound and Classical.choice; nothing else is claimed equivalent.".into(),
        "Unpromoted and unreplayed pairs are not claimed different.".into(),
        "Reverse dependents are counted inside the audited corpus only; code outside it (other projects, scripts, tactics naming a lemma in a string) is not seen.".into(),
        "Attribute checks cover what the exporter queried (simp, instance, coe, ext, reducibility); the certificate lists what it could not query.".into(),
        "Unreferenced theorems may be the project's final results; they are listed, not recommended for removal.".into(),
        "No compression, consolidation or proof-size claim; verified_mathematical_consolidation stays refused until Phase 10.".into(),
        "receipt.json is integrity only (SHA-256), not a signature.".into(),
    ]
}

fn md_escape(s: &str) -> String {
    s.replace('|', "\\|").replace('`', "'")
}

pub fn render_markdown(d: &Dossier) -> String {
    let mut s = String::new();
    s.push_str("# AlephIR audit dossier\n\nAuthorityEffect: None.\n\n");
    s.push_str(&format!("Schema `{}`. Tool `{}`. Input mode `{}`.\n\n", d.schema, d.tool, d.input_mode));
    s.push_str(&format!(
        "Corpus: {} declarations in {} modules. Whole project: {} ({}).\n\n",
        d.declarations, d.modules, d.corpus_whole, md_escape(&d.corpus_whole_detail)
    ));
    s.push_str("## Answers\n\n| # | Question | Status | Answer |\n|---|---|---|---|\n");
    for q in &d.questions {
        s.push_str(&format!("| {} | {} | {} | {} |\n", q.id, q.question, q.status, md_escape(&q.answer)));
    }
    s.push_str("\n## Axioms, sorry and unsafe\n\n");
    s.push_str(&format!(
        "Status counts: {:?}. Categories: {:?}. Safety: {:?}. Disagreements with Lean's census: {}.\n\n",
        d.axiom_census.axiom_status_counts, d.axiom_census.category_counts,
        d.axiom_census.safety_status_counts, d.axiom_census.disagreements.len()
    ));
    if !d.axiom_census.flagged.is_empty() {
        s.push_str("| Declaration | Module | Axioms | Witness |\n|---|---|---|---|\n");
        for e in &d.axiom_census.flagged {
            let w = e.witnesses.first().map_or(String::new(), |w| w.path.join(" → "));
            s.push_str(&format!(
                "| `{}` | {} | {} | {} |\n",
                md_escape(&e.name), md_escape(&e.module), md_escape(&e.nonstandard_axioms.join(", ")), md_escape(&w)
            ));
        }
        if d.axiom_census.flagged_truncated {
            s.push_str(&format!("\n(first {} of {} shown)\n", d.axiom_census.flagged.len(), d.axiom_census.flagged_total));
        }
    }
    s.push_str(&format!(
        "\n## Duplicate statements\n\n{} clusters (equal L2a keys); {} with equal exact type keys. Replay: {}, {} of {} candidate pairs promoted.\n\n",
        d.clusters_total, d.exact_type_key_clusters, md_escape(&d.replay.status), d.replay.promoted, d.replay.candidates
    ));
    if !d.clusters.is_empty() {
        s.push_str("| Status | Kept | Members | Type keys |\n|---|---|---|---|\n");
        for c in &d.clusters {
            s.push_str(&format!(
                "| {} | `{}` | {} | {} |\n",
                c.status, md_escape(&c.representative),
                md_escape(&c.members.join(", ")), c.distinct_type_keys
            ));
        }
    }
    s.push_str("\n## Removal candidates (scoped; clean rebuild required)\n\n");
    s.push_str(&format!("Status: `{}`. {}\n\n", d.trim.status, md_escape(&d.trim.status_detail)));
    if let Some(exit) = d.trim.rebuild.get("exit") {
        s.push_str(&format!("Clean rebuild without the removals: exit `{exit}`. Clients outside the project were not checked.\n\n"));
    }
    if d.trim.public_interface.get("status").and_then(Value::as_str) == Some("breaking") {
        s.push_str("Public interface: **breaking** (every removed name leaves it).\n\n");
    }
    if !d.trim.removable_duplicates.is_empty() {
        s.push_str("| Remove | Kept duplicate | Reverse deps | Attributes | Not covered |\n|---|---|---|---|---|\n");
        for c in &d.trim.removable_duplicates {
            s.push_str(&format!(
                "| `{}` | `{}` | {} | none ({}) | {} |\n",
                md_escape(&c.name), md_escape(c.kept_duplicate.as_deref().unwrap_or("")),
                c.reverse_dependents_in_corpus, c.attribute_status,
                md_escape(&c.attribute_scope_not_covered.join("; "))
            ));
        }
    }
    if !d.trim.refused_duplicates.is_empty() {
        s.push_str("\nVerified duplicates kept:\n\n");
        for r in &d.trim.refused_duplicates {
            s.push_str(&format!("- `{}`: {}\n", md_escape(&r.name), md_escape(&r.reasons.join("; "))));
        }
    }
    s.push_str(&format!(
        "\nUnreferenced attribute-free theorems (not claimed removable): {}.\n",
        d.trim.unreferenced_theorems_total
    ));
    s.push_str("\n## Dependency hubs\n\n");
    for h in &d.dependency_hubs {
        s.push_str(&format!("- `{}` ({}): {} reverse dependents\n", md_escape(&h.name), md_escape(&h.module), h.reverse_dependents));
    }
    s.push_str("\n## Inputs\n\n");
    for f in &d.inputs {
        s.push_str(&format!("- `{}` sha256 `{}` ({} bytes)\n", md_escape(&f.path), f.sha256, f.bytes));
    }
    s.push_str("\n## Not claimed\n\n");
    for n in &d.non_claims {
        s.push_str(&format!("- {n}\n"));
    }
    s
}
