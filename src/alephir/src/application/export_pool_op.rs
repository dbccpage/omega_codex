//! `aleph-ir export-pool`: parallel native `aleph-export-ir` workers over
//! the Lean modules of a published `sync` database, with per-module job
//! state in SQLite (TARGET 005; replaces the serial Python `worker.py`
//! loop and the `run_state.json` rewrite per module).
//!
//! AuthorityEffect: None. A `done` job means: the exporter exited 0, every
//! stdout line is a JSON record of that module, exactly one export receipt
//! came back naming this module and this `.olean` with the pre-run digest,
//! and shard and receipt were renamed into place. It does not mean the
//! receipt validates, that every declaration was exported, or that the
//! records are faithful. Those checks belong to
//! `export_provenance.validate_receipt` and ingest, which read the
//! receipt preserved with each shard.
//!
//! Preconditions: the sync database is published (its newest run is
//! complete, F01), and this process owns both the database and the output
//! directory (F05); otherwise the run refuses with a typed outcome.
//!
//! Reuse (F02, F03). A `done` job is current, and skipped, only when all
//! of these equal what its row recorded:
//! * the source closure fingerprint (`sync`);
//! * the exporter digest, export settings and artifact root;
//! * the job's environment digest: SHA-256 (length-prefixed fields) over
//!   the toolchain library digest, the module's own `.olean`,
//!   `.olean.server`, `.olean.private` identities, and the same three
//!   identities of every project module the exporter loaded (from the
//!   receipt's `loaded_modules`);
//! * the SHA-256 of its shard file and of its receipt file.
//!
//! The toolchain library digest covers every `.olean*` file under the
//! toolchain library directory (`--toolchain-libdir`, or
//! `lean --print-libdir`), so a loaded core module is bound without
//! listing it per job. A file identity is its SHA-256. Fast path: the
//! cached SHA-256 is reused when size and mtime are unchanged and the
//! mtime is older than the time it was hashed by `RACY_WINDOW_NS`
//! (ASSUMED: a content change moves size or mtime outside that window).
//! `--verify-artifacts` rehashes every artifact, shard and receipt file.
//!
//! Write pattern: workers never touch SQLite. The calling thread is the
//! only writer and writes one row per finished job.
//!
//! Retention (F06): a shard and receipt on disk always belong to a `done`
//! row. A job whose source vanished loses its row and files; a job that
//! becomes failed or artifact-missing loses its old files.

use crate::application::sync_op::RACY_WINDOW_NS;
use crate::domain::inventory::module_components;
use crate::infrastructure::export_runner::{
    receipt_path_of, run_export_job, ExportJob, ExportSettings, JobResult, JobState,
};
use crate::infrastructure::owner_lock::{db_lock_path, out_lock_path, resolve_db_path, OwnerLock};
use crate::infrastructure::source_scan::mtime_ns;
use crate::infrastructure::sync_store::{
    CachedArtifact, ExportJobRow, ExportJobWrite, Publication, PublishedFile, SyncStore,
};
use crate::outcome::{
    EngineError, EngineResult, MathematicalOutcome, PartialReceipt, RefusalReason,
};
use rayon::prelude::*;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const EXPORT_POOL_REPORT_SCHEMA: &str = "aleph_ir.export-pool-report/v2";
pub const EXPORT_ENV_DIGEST_VERSION: &str = "aleph_ir.export-env/v1";
const SHARD_ROLES: [&str; 3] = ["olean", "olean.server", "olean.private"];

#[derive(Clone, Debug)]
pub struct ExportPoolConfig {
    pub sync_db: PathBuf,
    pub olean_root: PathBuf,
    pub out_dir: PathBuf,
    pub exporter: PathBuf,
    pub toolchain_libdir: Option<PathBuf>,
    pub jobs: usize,
    pub include_proofs: bool,
    /// `--shared-exprs` (phase 10.1B): records carry a shared node table.
    pub shared_exprs: bool,
    pub max_decls: Option<usize>,
    pub timeout_s: u64,
    pub path_prefix: Option<String>,
    pub limit: Option<usize>,
    pub retry_failed: bool,
    pub verify_artifacts: bool,
}

#[derive(Clone, Debug, Serialize, Default)]
pub struct ExportPoolReport {
    pub schema: String,
    pub exporter_path: String,
    pub exporter_sha256: String,
    pub settings: String,
    pub timeout_s: u64,
    pub artifact_root: String,
    pub toolchain_libdir: String,
    pub toolchain_files: usize,
    pub toolchain_digest: String,
    pub env_digest_version: String,
    pub verify_artifacts: bool,
    pub reuse_rule: String,
    pub parallel_jobs: usize,
    pub modules_considered: usize,
    pub current_skipped: usize,
    pub failed_current_skipped: usize,
    pub artifact_missing: usize,
    pub exported: usize,
    pub failed: BTreeMap<String, usize>,
    pub reexport_reasons: BTreeMap<String, usize>,
    pub records_total: usize,
    pub shard_bytes_total: u64,
    pub job_rows_written: usize,
    pub artifacts_checked: usize,
    pub artifacts_hashed: usize,
    pub artifact_bytes_hashed: u64,
    pub stale_tmp_removed: usize,
    pub stale_jobs_removed: usize,
    pub stale_files_removed: usize,
    pub stale_jobs_deferred: usize,
    pub orphan_files_removed: usize,
    pub out_dir: String,
    pub pending_remaining: usize,
    pub elapsed_ms: u64,
    pub phase_ms: BTreeMap<String, u64>,
    pub sum_job_ms: u64,
    pub max_job_ms: u64,
    pub non_claims: Vec<String>,
}

fn now_ns() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| i64::try_from(d.as_nanos()).unwrap_or(i64::MAX))
        .unwrap_or(0)
}

fn sha256_file(path: &Path) -> std::io::Result<(String, u64)> {
    let mut f = fs::File::open(path)?;
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    let mut total = 0u64;
    loop {
        let n = f.read(&mut buf)?;
        if n == 0 {
            break;
        }
        total += n as u64;
        h.update(&buf[..n]);
    }
    Ok((format!("{:x}", h.finalize()), total))
}

/// `<olean_root>/<components...>.olean`, Lake's library layout.
pub fn olean_path(olean_root: &Path, module: &str) -> PathBuf {
    let mut p = olean_root.to_path_buf();
    for c in module_components(module) {
        p.push(c);
    }
    let mut s = p.into_os_string();
    s.push(".olean");
    PathBuf::from(s)
}

fn role_path(olean: &Path, role: &str) -> PathBuf {
    let mut s = olean.as_os_str().to_owned();
    s.push(&role["olean".len()..]);
    PathBuf::from(s)
}

/// Shard location: content-free, filesystem-safe name from the source path.
pub fn shard_rel(path: &str) -> String {
    let h = format!("{:x}", Sha256::digest(path.as_bytes()));
    format!("shards/{}/{}.jsonl", &h[..2], h)
}

fn receipt_rel(shard_rel: &str) -> String {
    receipt_path_of(Path::new(shard_rel))
        .to_string_lossy()
        .into_owned()
}

fn remove_stale_tmp(dir: &Path) -> usize {
    let mut removed = 0;
    let Ok(entries) = fs::read_dir(dir) else {
        return 0;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            removed += remove_stale_tmp(&p);
        } else if p.extension().is_some_and(|x| x == "tmp") && fs::remove_file(&p).is_ok() {
            removed += 1;
        }
    }
    removed
}

/// Identity of one file now.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Ident {
    Absent,
    Present(String),
    Unreadable(String),
}

impl Ident {
    fn token(&self) -> String {
        match self {
            Ident::Absent => "absent".to_owned(),
            Ident::Present(s) => format!("sha256:{s}"),
            Ident::Unreadable(e) => format!("unreadable:{e}"),
        }
    }
    fn sha(&self) -> Option<&str> {
        match self {
            Ident::Present(s) => Some(s),
            _ => None,
        }
    }
}

/// File identities for this invocation, backed by the `export_artifact`
/// cache.
struct Identities {
    cache: HashMap<String, CachedArtifact>,
    now: HashMap<PathBuf, Ident>,
    /// (size, mtime_ns) each present file had when its identity was taken.
    stat: HashMap<PathBuf, (i64, i64)>,
    strict: bool,
    dirty: Vec<(String, CachedArtifact)>,
    checked: usize,
    hashed: usize,
    bytes_hashed: u64,
}

enum Probe {
    Absent,
    Unreadable(String),
    Cached(String, (i64, i64)),
    Hashed(String, CachedArtifact, u64),
}

impl Identities {
    fn probe(path: &Path, cached: Option<&CachedArtifact>, strict: bool) -> Probe {
        let meta = match fs::metadata(path) {
            Ok(m) if m.is_file() => m,
            Ok(_) => return Probe::Unreadable("not a regular file".into()),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Probe::Absent,
            Err(e) => return Probe::Unreadable(e.to_string()),
        };
        let size = i64::try_from(meta.len()).unwrap_or(i64::MAX);
        let mtime = mtime_ns(&meta);
        if let Some(c) = cached {
            if !strict
                && c.size == size
                && c.mtime_ns == mtime
                && mtime.saturating_add(RACY_WINDOW_NS) < c.checked_ns
            {
                return Probe::Cached(c.sha256.clone(), (size, mtime));
            }
        }
        let checked_ns = now_ns();
        match sha256_file(path) {
            Ok((sha, n)) => Probe::Hashed(
                sha.clone(),
                CachedArtifact {
                    size,
                    mtime_ns: mtime,
                    sha256: sha,
                    checked_ns,
                },
                n,
            ),
            Err(e) => Probe::Unreadable(e.to_string()),
        }
    }

    fn absorb(&mut self, path: PathBuf, probe: Probe) -> Ident {
        self.checked += 1;
        let ident = match probe {
            Probe::Absent => Ident::Absent,
            Probe::Unreadable(e) => Ident::Unreadable(e),
            Probe::Cached(s, st) => {
                self.stat.insert(path.clone(), st);
                Ident::Present(s)
            }
            Probe::Hashed(s, row, n) => {
                self.hashed += 1;
                self.bytes_hashed += n;
                self.stat.insert(path.clone(), (row.size, row.mtime_ns));
                let key = path.to_string_lossy().into_owned();
                self.cache.insert(key.clone(), row.clone());
                self.dirty.push((key, row));
                Ident::Present(s)
            }
        };
        self.now.insert(path, ident.clone());
        ident
    }

    /// Resolve many paths in parallel (stat, and hash where needed).
    fn resolve_many(&mut self, paths: impl IntoIterator<Item = PathBuf>) {
        let todo: Vec<PathBuf> = paths
            .into_iter()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .filter(|p| !self.now.contains_key(p))
            .collect();
        let cache = &self.cache;
        let strict = self.strict;
        let probes: Vec<(PathBuf, Probe)> = todo
            .into_par_iter()
            .map(|p| {
                let probe = Self::probe(&p, cache.get(p.to_string_lossy().as_ref()), strict);
                (p, probe)
            })
            .collect();
        for (p, probe) in probes {
            self.absorb(p, probe);
        }
    }

    fn get(&mut self, path: &Path) -> Ident {
        if let Some(i) = self.now.get(path) {
            return i.clone();
        }
        let probe = Self::probe(
            path,
            self.cache.get(path.to_string_lossy().as_ref()),
            self.strict,
        );
        self.absorb(path.to_path_buf(), probe)
    }

    /// Input fence for one file the exporter read (review of 2abc14bf, P1).
    /// The file must not have been modified at or after `started` (less
    /// the racy window), and its identity now must equal the identity
    /// this run took before the job, if it took one. A file first hashed
    /// after the job is bound by the first condition alone.
    fn fence(&mut self, path: &Path, started: i64) -> Result<(), String> {
        let stat_now = match fs::metadata(path) {
            Ok(m) => Some((i64::try_from(m.len()).unwrap_or(i64::MAX), mtime_ns(&m))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(e) => return Err(format!("{}: {e}", path.display())),
        };
        if let Some((_, mtime)) = stat_now {
            if mtime.saturating_add(RACY_WINDOW_NS) >= started {
                return Err(format!(
                    "{} was modified at or after the export started",
                    path.display()
                ));
            }
        }
        let before = self.now.get(path).cloned();
        let same_stat = match (stat_now, self.stat.get(path)) {
            (Some(a), Some(b)) => a == *b,
            (None, None) => before.as_ref().is_none_or(|b| *b == Ident::Absent),
            _ => false,
        };
        if same_stat && before.is_some() {
            return Ok(());
        }
        self.now.remove(path);
        self.stat.remove(path);
        let after = self.get(path);
        match before {
            Some(b) if b != after => Err(format!(
                "{} changed while the export ran ({} -> {})",
                path.display(),
                b.token(),
                after.token()
            )),
            _ => Ok(()),
        }
    }

    /// Record a file this run just wrote and hashed.
    fn put_fresh(&mut self, path: &Path, sha: &str, size: u64, mtime: i64) {
        let row = CachedArtifact {
            size: i64::try_from(size).unwrap_or(i64::MAX),
            mtime_ns: mtime,
            sha256: sha.to_owned(),
            checked_ns: now_ns(),
        };
        self.stat.insert(path.to_path_buf(), (row.size, mtime));
        self.cache
            .insert(path.to_string_lossy().into_owned(), row.clone());
        self.dirty.push((path.to_string_lossy().into_owned(), row));
        self.now
            .insert(path.to_path_buf(), Ident::Present(sha.to_owned()));
    }

    fn flush(&mut self, store: &SyncStore) -> Result<(), EngineError> {
        let rows = std::mem::take(&mut self.dirty);
        store.put_artifacts(&rows)
    }
}

fn frame(h: &mut Sha256, field: &str) {
    h.update((field.len() as u64).to_be_bytes());
    h.update(field.as_bytes());
}

/// Constant inputs of every job's environment digest.
struct EnvCtx {
    exporter_sha: String,
    settings: String,
    artifact_root: PathBuf,
    toolchain_libdir: String,
    toolchain_digest: String,
}

impl EnvCtx {
    fn digest(&self, ids: &mut Identities, module: &str, deps: &[String]) -> String {
        let mut h = Sha256::new();
        frame(&mut h, EXPORT_ENV_DIGEST_VERSION);
        frame(&mut h, &self.exporter_sha);
        frame(&mut h, &self.settings);
        frame(&mut h, &self.artifact_root.to_string_lossy());
        frame(&mut h, &self.toolchain_libdir);
        frame(&mut h, &self.toolchain_digest);
        for m in std::iter::once(module).chain(deps.iter().map(String::as_str)) {
            frame(&mut h, m);
            let olean = olean_path(&self.artifact_root, m);
            for role in SHARD_ROLES {
                frame(&mut h, &ids.get(&role_path(&olean, role)).token());
            }
        }
        format!("{:x}", h.finalize())
    }

    fn paths(&self, module: &str, deps: &[String]) -> Vec<PathBuf> {
        std::iter::once(module)
            .chain(deps.iter().map(String::as_str))
            .flat_map(|m| {
                let olean = olean_path(&self.artifact_root, m);
                SHARD_ROLES.map(|r| role_path(&olean, r))
            })
            .collect()
    }
}

/// `artifact_set_digest` of Phase 02 (`export_provenance.artifact_set_digest`):
/// SHA-256 over `role:sha256` lines of the module's present shards.
fn artifact_set_digest(ids: &mut Identities, olean: &Path) -> Option<String> {
    let mut lines = Vec::new();
    for role in SHARD_ROLES {
        match ids.get(&role_path(olean, role)) {
            Ident::Present(s) => lines.push(format!("{role}:{s}")),
            Ident::Absent => {}
            Ident::Unreadable(_) => return None,
        }
    }
    Some(format!("{:x}", Sha256::digest(lines.join("\n").as_bytes())))
}

fn toolchain_files(libdir: &Path) -> Result<Vec<PathBuf>, EngineError> {
    let mut out = Vec::new();
    let mut stack = vec![libdir.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = fs::read_dir(&dir)
            .map_err(|e| EngineError::new("io-error", format!("{}: {e}", dir.display())))?;
        for e in rd {
            let e = e.map_err(|e| EngineError::new("io-error", e.to_string()))?;
            let ft = e
                .file_type()
                .map_err(|e| EngineError::new("io-error", e.to_string()))?;
            let p = e.path();
            if ft.is_dir() {
                stack.push(p);
            } else {
                let name = e.file_name();
                let name = name.to_string_lossy();
                if name.ends_with(".olean")
                    || name.ends_with(".olean.server")
                    || name.ends_with(".olean.private")
                {
                    out.push(p);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

fn resolve_toolchain(cfg: &ExportPoolConfig) -> Result<PathBuf, EngineError> {
    let dir = match &cfg.toolchain_libdir {
        Some(d) => d.clone(),
        None => {
            let out = std::process::Command::new("lean")
                .arg("--print-libdir")
                .output()
                .map_err(|e| {
                    EngineError::new(
                        "toolchain-not-found",
                        format!("`lean --print-libdir` failed ({e}); pass --toolchain-libdir"),
                    )
                })?;
            if !out.status.success() {
                return Err(EngineError::new(
                    "toolchain-not-found",
                    "`lean --print-libdir` exited non-zero; pass --toolchain-libdir",
                ));
            }
            PathBuf::from(String::from_utf8_lossy(&out.stdout).trim())
        }
    };
    fs::canonicalize(&dir)
        .map_err(|e| EngineError::new("toolchain-not-found", format!("{}: {e}", dir.display())))
}

/// Shard or receipt check against its job row.
fn published_ok(
    ids: &Identities,
    out_dir: &Path,
    rel: Option<&str>,
    sha: Option<&str>,
) -> Result<(), &'static str> {
    let (Some(rel), Some(sha)) = (rel, sha) else {
        return Err("missing");
    };
    match ids.now.get(&out_dir.join(rel)) {
        Some(Ident::Present(s)) if s == sha => Ok(()),
        Some(Ident::Present(_)) => Err("mismatch"),
        Some(Ident::Unreadable(_)) => Err("unreadable"),
        _ => Err("missing"),
    }
}

/// Remove a row's shard and receipt from the output directory that owns
/// them (review of 2abc14bf, P2). Another directory is touched only while
/// this process holds its lock; `None` means it is busy and nothing was
/// removed. A directory that no longer exists has nothing to remove.
fn remove_published(out_dir: &Path, prior: &ExportJobRow) -> Option<usize> {
    let owner = Path::new(&prior.out_dir);
    let _foreign = if owner == out_dir || !owner.is_dir() {
        None
    } else {
        match OwnerLock::try_acquire(&out_lock_path(owner), "export-pool cleanup") {
            Ok(Ok(l)) => Some(l),
            _ => return None,
        }
    };
    let mut n = 0;
    for rel in [prior.shard.as_deref(), prior.receipt_file.as_deref()]
        .into_iter()
        .flatten()
    {
        if fs::remove_file(owner.join(rel)).is_ok() {
            n += 1;
        }
    }
    Some(n)
}

/// Owner marker of an output directory: the sync database whose rows name
/// its files. Another database's run refuses, so the orphan sweep never
/// removes files that only another database's rows name.
fn claim_out_dir(out_dir: &Path, db: &Path) -> Result<Result<(), String>, EngineError> {
    let marker = out_dir.join(".export-pool.owner");
    let want = db.to_string_lossy().into_owned();
    match fs::read_to_string(&marker) {
        Ok(have) if have.trim_end() == want => Ok(Ok(())),
        Ok(have) => Ok(Err(have.trim_end().to_owned())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            fs::write(&marker, format!("{want}\n"))
                .map_err(|e| EngineError::new("io-error", format!("{}: {e}", marker.display())))?;
            Ok(Ok(()))
        }
        Err(e) => Err(EngineError::new(
            "io-error",
            format!("{}: {e}", marker.display()),
        )),
    }
}

/// Crash recovery (review of 2abc14bf, P2): a final shard or receipt
/// under `shards/` that no row of this output directory names was
/// published by a run that died before its job row was written. Remove it.
fn sweep_orphans(dir: &Path, out_dir: &Path, named: &HashSet<PathBuf>) -> usize {
    let mut removed = 0;
    let Ok(entries) = fs::read_dir(dir) else {
        return 0;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            removed += sweep_orphans(&p, out_dir, named);
            continue;
        }
        let name = e.file_name();
        let name = name.to_string_lossy();
        let ours = name.ends_with(".jsonl") || name.ends_with(".receipt.json");
        let rel = p.strip_prefix(out_dir).map(Path::to_path_buf);
        if ours && rel.is_ok_and(|r| !named.contains(&r)) && fs::remove_file(&p).is_ok() {
            removed += 1;
        }
    }
    removed
}

struct Pending {
    path: String,
    module: String,
    fingerprint: String,
    olean: PathBuf,
    olean_sha: String,
    shard_rel: String,
    prior: Option<ExportJobRow>,
}

fn refused(code: &str, detail: String) -> EngineResult<ExportPoolReport> {
    Ok(MathematicalOutcome::Refused(RefusalReason::new(
        code, detail,
    )))
}

pub fn run_export_pool(cfg: &ExportPoolConfig) -> EngineResult<ExportPoolReport> {
    let t0 = Instant::now();
    let mut phase_ms = BTreeMap::new();
    let db_path = resolve_db_path(&cfg.sync_db)?;
    let db_lock = db_lock_path(&db_path);
    let _db_owner = match OwnerLock::try_acquire(&db_lock, "export-pool")? {
        Ok(l) => l,
        Err(holder) => {
            return refused(
                "store-busy",
                format!(
                    "{} is owned by another live process ({holder})",
                    db_lock.display()
                ),
            )
        }
    };
    fs::create_dir_all(&cfg.out_dir).map_err(|e| EngineError::new("io-error", e.to_string()))?;
    let out_dir = fs::canonicalize(&cfg.out_dir)
        .map_err(|e| EngineError::new("io-error", format!("{}: {e}", cfg.out_dir.display())))?;
    let out_lock = out_lock_path(&out_dir);
    let _out_owner = match OwnerLock::try_acquire(&out_lock, "export-pool")? {
        Ok(l) => l,
        Err(holder) => {
            return refused(
                "export-out-busy",
                format!(
                    "{} is owned by another live process ({holder})",
                    out_lock.display()
                ),
            )
        }
    };
    if let Err(other) = claim_out_dir(&out_dir, &db_path)? {
        return refused(
            "export-out-foreign",
            format!(
                "{} holds the shards of sync database {other}, not {}",
                out_dir.display(),
                db_path.display()
            ),
        );
    }
    let store = SyncStore::open(&db_path)?;
    match store.publication()? {
        Publication::Published { .. } => {}
        Publication::NeverSynced => {
            return refused(
                "sync-required",
                "run `aleph-ir sync` to completion on this database first".into(),
            )
        }
        Publication::Unpublished { run_id, state } => {
            return refused(
                "sync-unpublished",
                format!(
                    "newest sync run {run_id} is {state}: its fact rows are not covered by \
                     published closures. Run `aleph-ir sync` to completion first"
                ),
            )
        }
    }
    if !cfg.exporter.is_file() {
        return Err(EngineError::new(
            "exporter-not-found",
            format!(
                "{} is not a file (build it with `lake build aleph-export-ir`)",
                cfg.exporter.display()
            ),
        ));
    }
    let exporter_sha = sha256_file(&cfg.exporter)
        .map_err(|e| EngineError::new("io-error", format!("{}: {e}", cfg.exporter.display())))?
        .0;
    let artifact_root = fs::canonicalize(&cfg.olean_root)
        .map_err(|e| EngineError::new("io-error", format!("{}: {e}", cfg.olean_root.display())))?;
    let toolchain = resolve_toolchain(cfg)?;
    // The shared encoding is part of the settings only when asked for, so an
    // existing tree pool keeps its settings string (and its reuse).
    let settings = format!(
        "include_proofs={};max={}{}",
        cfg.include_proofs,
        cfg.max_decls
            .map_or("default".to_owned(), |m| m.to_string()),
        if cfg.shared_exprs { ";expr_encoding=shared-dag/v1" } else { "" }
    );
    let timeout_s = cfg.timeout_s.max(1);
    let mut report = ExportPoolReport {
        schema: EXPORT_POOL_REPORT_SCHEMA.to_owned(),
        exporter_path: cfg.exporter.to_string_lossy().into_owned(),
        exporter_sha256: exporter_sha.clone(),
        settings: settings.clone(),
        timeout_s,
        artifact_root: artifact_root.to_string_lossy().into_owned(),
        out_dir: out_dir.to_string_lossy().into_owned(),
        toolchain_libdir: toolchain.to_string_lossy().into_owned(),
        env_digest_version: EXPORT_ENV_DIGEST_VERSION.to_owned(),
        verify_artifacts: cfg.verify_artifacts,
        reuse_rule: if cfg.verify_artifacts {
            "strict: every artifact, shard and receipt file rehashed".into()
        } else {
            "fast: cached SHA-256 reused when size and mtime are unchanged and mtime is 2 s older \
             than the hash (ASSUMED: content change moves size or mtime outside that window); \
             --verify-artifacts rehashes"
                .into()
        },
        parallel_jobs: cfg.jobs.max(1),
        // Safe: this process owns the output directory (F05).
        stale_tmp_removed: remove_stale_tmp(&out_dir.join("shards")),
        non_claims: vec![
            "done = exit 0, well-formed records of the module, one receipt naming this module and \
             artifact digest, shard and receipt in place"
                .into(),
            "receipts are preserved, not validated or authenticated here".into(),
            "declaration completeness and record fidelity are not checked here".into(),
        ],
        ..Default::default()
    };

    let t = Instant::now();
    let modules = store.lean_modules()?;
    let mut jobs_known = store.export_jobs()?;
    // F06: rows whose source path is gone lose their row and files.
    let live: HashSet<&str> = modules.iter().map(|(p, _, _)| p.as_str()).collect();
    let stale: Vec<String> = jobs_known
        .keys()
        .filter(|p| !live.contains(p.as_str()))
        .cloned()
        .collect();
    for path in stale {
        if let Some(prior) = jobs_known.get(&path) {
            match remove_published(&out_dir, prior) {
                Some(n) => report.stale_files_removed += n,
                None => {
                    // Its output directory is busy: keep the row so a later
                    // run there (or its orphan sweep) removes the files.
                    report.stale_jobs_deferred += 1;
                    continue;
                }
            }
        }
        jobs_known.remove(&path);
        store.delete_export_job(&path)?;
        report.stale_jobs_removed += 1;
    }
    drop(live);
    let named: HashSet<PathBuf> = jobs_known
        .values()
        .filter(|r| Path::new(&r.out_dir) == out_dir)
        .flat_map(|r| [r.shard.clone(), r.receipt_file.clone()])
        .flatten()
        .map(PathBuf::from)
        .collect();
    report.orphan_files_removed = sweep_orphans(&out_dir.join("shards"), &out_dir, &named);

    let selected: Vec<&(String, String, String)> = modules
        .iter()
        .filter(|(path, _, _)| {
            cfg.path_prefix
                .as_deref()
                .is_none_or(|prefix| path.starts_with(prefix))
        })
        .collect();
    report.modules_considered = selected.len();

    let mut ids = Identities {
        cache: store.artifact_cache()?,
        now: HashMap::new(),
        stat: HashMap::new(),
        strict: cfg.verify_artifacts,
        dirty: Vec::new(),
        checked: 0,
        hashed: 0,
        bytes_hashed: 0,
    };
    let tc_files = toolchain_files(&toolchain)?;
    report.toolchain_files = tc_files.len();
    let mut ctx = EnvCtx {
        exporter_sha: exporter_sha.clone(),
        settings: settings.clone(),
        artifact_root: artifact_root.clone(),
        toolchain_libdir: report.toolchain_libdir.clone(),
        toolchain_digest: String::new(),
    };
    let mut universe: Vec<PathBuf> = tc_files.clone();
    for (path, module, _) in &selected {
        let prior = jobs_known.get(path.as_str());
        let deps = prior.map_or(&[][..], |p| p.env_modules.as_slice());
        universe.extend(ctx.paths(module, deps));
        if let Some(p) = prior {
            for rel in [p.shard.as_deref(), p.receipt_file.as_deref()]
                .into_iter()
                .flatten()
            {
                universe.push(out_dir.join(rel));
            }
        }
    }
    ids.resolve_many(universe);
    {
        let mut h = Sha256::new();
        frame(&mut h, "aleph_ir.toolchain-lib/v1");
        for f in &tc_files {
            let rel = f.strip_prefix(&toolchain).unwrap_or(f);
            frame(&mut h, &rel.to_string_lossy());
            frame(&mut h, &ids.get(f).token());
        }
        ctx.toolchain_digest = format!("{:x}", h.finalize());
    }
    report.toolchain_digest = ctx.toolchain_digest.clone();
    ids.flush(&store)?;
    phase_ms.insert("identities".to_owned(), t.elapsed().as_millis() as u64);

    let t = Instant::now();
    let now = now_ns();
    let mut pending: Vec<Pending> = Vec::new();
    for (path, module, fingerprint) in selected {
        let olean = olean_path(&artifact_root, module);
        let prior = jobs_known.get(path.as_str()).cloned();
        let olean_ident = ids.get(&olean);
        if olean_ident == Ident::Absent {
            report.artifact_missing += 1;
            let unchanged = prior
                .as_ref()
                .is_some_and(|p| p.state == "artifact-missing" && &p.fingerprint == fingerprint);
            if !unchanged {
                if let Some(p) = &prior {
                    report.stale_files_removed += remove_published(&out_dir, p).unwrap_or(0);
                }
                store.record_export_job(&ExportJobWrite {
                    path,
                    module,
                    fingerprint,
                    exporter_sha256: &exporter_sha,
                    settings: &settings,
                    timeout_s: timeout_s as i64,
                    artifact_root: &report.artifact_root,
                    out_dir: &report.out_dir,
                    olean_sha256: None,
                    artifact_set_digest: None,
                    env_digest: None,
                    env_modules: &[],
                    state: "artifact-missing",
                    reason: "olean-not-found",
                    exit_code: None,
                    records: 0,
                    receipts: 0,
                    shard: None,
                    receipt: None,
                    receipt_json: None,
                    stderr_tail: &olean.to_string_lossy(),
                    elapsed_ms: 0,
                    attempts: prior.as_ref().map_or(0, |p| p.attempts),
                    finished_ns: now,
                })?;
                report.job_rows_written += 1;
            }
            continue;
        }
        let reason: String = match &prior {
            None => "new".into(),
            Some(p) if &p.fingerprint != fingerprint => "source-closure-changed".into(),
            Some(p) if p.exporter_sha256 != exporter_sha => "exporter-changed".into(),
            Some(p) if p.settings != settings => "settings-changed".into(),
            Some(p) if p.artifact_root != report.artifact_root => "artifact-root-changed".into(),
            Some(p) if p.out_dir != report.out_dir => {
                // Its files live in another output directory: remove them
                // there (when not busy) and export here.
                report.stale_files_removed += remove_published(&out_dir, p).unwrap_or(0);
                "out-dir-changed".into()
            }
            Some(p) => {
                let env = ctx.digest(&mut ids, module, &p.env_modules);
                if p.env_digest.as_deref() != Some(env.as_str()) {
                    "artifact-environment-changed".into()
                } else if p.state == "done" {
                    match published_ok(
                        &ids,
                        &out_dir,
                        p.shard.as_deref(),
                        p.shard_sha256.as_deref(),
                    )
                    .map_err(|e| format!("shard-{e}"))
                    .and_then(|()| {
                        published_ok(
                            &ids,
                            &out_dir,
                            p.receipt_file.as_deref(),
                            p.receipt_sha256.as_deref(),
                        )
                        .map_err(|e| format!("receipt-{e}"))
                    }) {
                        Ok(()) => {
                            report.current_skipped += 1;
                            continue;
                        }
                        Err(r) => r,
                    }
                } else if p.state == "failed" {
                    if p.reason == "artifact-changed-during-export" {
                        "previous-artifact-changed-during-export".into()
                    } else if p.timeout_s != timeout_s as i64 {
                        "timeout-changed".into()
                    } else if cfg.retry_failed {
                        "retry-failed".into()
                    } else {
                        report.failed_current_skipped += 1;
                        continue;
                    }
                } else {
                    format!("previous-{}", p.state)
                }
            }
        };
        *report.reexport_reasons.entry(reason).or_default() += 1;
        let olean_sha = match olean_ident {
            Ident::Present(s) => s,
            other => {
                *report
                    .failed
                    .entry("artifact-unreadable".into())
                    .or_default() += 1;
                if let Some(p) = &prior {
                    report.stale_files_removed += remove_published(&out_dir, p).unwrap_or(0);
                }
                let env = ctx.digest(&mut ids, module, &[]);
                store.record_export_job(&ExportJobWrite {
                    path,
                    module,
                    fingerprint,
                    exporter_sha256: &exporter_sha,
                    settings: &settings,
                    timeout_s: timeout_s as i64,
                    artifact_root: &report.artifact_root,
                    out_dir: &report.out_dir,
                    olean_sha256: None,
                    artifact_set_digest: None,
                    env_digest: Some(&env),
                    env_modules: &[],
                    state: "failed",
                    reason: "artifact-unreadable",
                    exit_code: None,
                    records: 0,
                    receipts: 0,
                    shard: None,
                    receipt: None,
                    receipt_json: None,
                    stderr_tail: &other.token(),
                    elapsed_ms: 0,
                    attempts: prior.as_ref().map_or(0, |p| p.attempts) + 1,
                    finished_ns: now,
                })?;
                report.job_rows_written += 1;
                continue;
            }
        };
        pending.push(Pending {
            path: path.clone(),
            module: module.clone(),
            fingerprint: fingerprint.clone(),
            shard_rel: shard_rel(path),
            olean,
            olean_sha,
            prior,
        });
    }
    ids.flush(&store)?;
    phase_ms.insert("decide".to_owned(), t.elapsed().as_millis() as u64);

    let mut cut = false;
    if let Some(limit) = cfg.limit {
        if pending.len() > limit {
            report.pending_remaining = pending.len() - limit;
            pending.truncate(limit);
            cut = true;
        }
    }

    let t = Instant::now();
    let settings_run = ExportSettings {
        exporter: cfg.exporter.clone(),
        lean_path: artifact_root.to_string_lossy().into_owned(),
        include_proofs: cfg.include_proofs,
        shared_exprs: cfg.shared_exprs,
        max_decls: cfg.max_decls,
        timeout: Duration::from_secs(timeout_s),
    };
    // Phase 10.1F: an olean written less than `RACY_WINDOW_NS` before its
    // export starts fails the fence below ("artifact-changed-during-export"),
    // so `lake build` followed at once by an export lost the changed module
    // for that run. Wait (at most the window) until every pending artifact is
    // older than the window instead.
    let newest = pending
        .iter()
        .filter_map(|p| fs::metadata(&p.olean).ok().map(|m| mtime_ns(&m)))
        .max()
        .unwrap_or(0);
    let wait_ns = newest.saturating_add(RACY_WINDOW_NS).saturating_add(50_000_000).saturating_sub(now_ns());
    if wait_ns > 0 {
        std::thread::sleep(Duration::from_nanos(u64::try_from(wait_ns.min(RACY_WINDOW_NS + 50_000_000)).unwrap_or(0)));
    }
    let queue = Arc::new(Mutex::new(pending.into_iter().rev().collect::<Vec<_>>()));
    let (tx, rx) = mpsc::channel::<(Pending, i64, JobResult)>();
    std::thread::scope(|scope| -> Result<(), EngineError> {
        for _ in 0..cfg.jobs.max(1) {
            let queue = Arc::clone(&queue);
            let tx = tx.clone();
            let run_cfg = settings_run.clone();
            let out_dir = out_dir.clone();
            scope.spawn(move || loop {
                let next = queue.lock().ok().and_then(|mut q| q.pop());
                let Some(p) = next else { break };
                let job = ExportJob {
                    path: p.path.clone(),
                    module: p.module.clone(),
                    olean: p.olean.clone(),
                    olean_sha256: p.olean_sha.clone(),
                    shard: out_dir.join(&p.shard_rel),
                };
                let started = now_ns();
                let res = run_export_job(&job, &run_cfg);
                if tx.send((p, started, res)).is_err() {
                    break;
                }
            });
        }
        drop(tx);
        // Single writer: one row per finished job.
        for (p, started, mut r) in rx {
            let finished = now_ns();
            report.sum_job_ms += r.elapsed_ms;
            report.max_job_ms = report.max_job_ms.max(r.elapsed_ms);
            let mut env_modules: Vec<String> = Vec::new();
            if r.state == JobState::Done {
                // Bind the compiled environment the exporter loaded.
                let mut deps = BTreeSet::new();
                let mut unresolved = Vec::new();
                for m in &r.loaded_modules {
                    if m == &p.module {
                        continue;
                    }
                    if ids.get(&olean_path(&artifact_root, m)).sha().is_some() {
                        deps.insert(m.clone());
                    } else if !olean_path(&toolchain, m).is_file() {
                        unresolved.push(m.clone());
                    }
                }
                if unresolved.is_empty() {
                    env_modules = deps.into_iter().collect();
                    // P1: bind the row to the bytes the exporter read.
                    let fence = ctx
                        .paths(&p.module, &env_modules)
                        .iter()
                        .try_for_each(|f| ids.fence(f, started));
                    if let Err(why) = fence {
                        let _ = fs::remove_file(out_dir.join(&p.shard_rel));
                        let _ = fs::remove_file(out_dir.join(receipt_rel(&p.shard_rel)));
                        r.state = JobState::Failed("artifact-changed-during-export".into());
                        r.stderr_tail = why;
                        env_modules.clear();
                    }
                } else {
                    let _ = fs::remove_file(out_dir.join(&p.shard_rel));
                    let _ = fs::remove_file(out_dir.join(receipt_rel(&p.shard_rel)));
                    r.state = JobState::Failed("env-module-unresolved".into());
                    r.stderr_tail = format!(
                        "loaded modules under neither the artifact root nor the toolchain: {}",
                        unresolved.join(", ")
                    );
                }
            }
            let env = ctx.digest(&mut ids, &p.module, &env_modules);
            let set_digest = artifact_set_digest(&mut ids, &p.olean);
            let receipt_rel_s = receipt_rel(&p.shard_rel);
            let done = r.state == JobState::Done;
            let (state, reason) = match &r.state {
                JobState::Done => {
                    report.exported += 1;
                    report.records_total += r.records;
                    report.shard_bytes_total += r.shard_bytes;
                    ids.put_fresh(
                        &out_dir.join(&p.shard_rel),
                        &r.shard_sha256,
                        r.shard_bytes,
                        r.shard_mtime_ns,
                    );
                    ids.put_fresh(
                        &out_dir.join(&receipt_rel_s),
                        &r.receipt_sha256,
                        r.receipt_bytes,
                        r.receipt_mtime_ns,
                    );
                    ("done", "exported".to_owned())
                }
                JobState::Failed(code) => {
                    *report.failed.entry(code.clone()).or_default() += 1;
                    if let Some(prior) = &p.prior {
                        report.stale_files_removed +=
                            remove_published(&out_dir, prior).unwrap_or(0);
                    }
                    ("failed", code.clone())
                }
            };
            store.record_export_job(&ExportJobWrite {
                path: &p.path,
                module: &p.module,
                fingerprint: &p.fingerprint,
                exporter_sha256: &exporter_sha,
                settings: &settings,
                timeout_s: timeout_s as i64,
                artifact_root: &report.artifact_root,
                out_dir: &report.out_dir,
                olean_sha256: Some(&p.olean_sha),
                artifact_set_digest: set_digest.as_deref(),
                env_digest: Some(&env),
                env_modules: &env_modules,
                state,
                reason: &reason,
                exit_code: r.exit_code,
                records: r.records,
                receipts: r.receipts,
                shard: done.then_some(PublishedFile {
                    rel: &p.shard_rel,
                    sha256: &r.shard_sha256,
                    bytes: i64::try_from(r.shard_bytes).unwrap_or(i64::MAX),
                }),
                receipt: done.then_some(PublishedFile {
                    rel: &receipt_rel_s,
                    sha256: &r.receipt_sha256,
                    bytes: i64::try_from(r.receipt_bytes).unwrap_or(i64::MAX),
                }),
                receipt_json: if done {
                    r.receipt_json.as_deref()
                } else {
                    None
                },
                stderr_tail: &r.stderr_tail,
                elapsed_ms: r.elapsed_ms,
                attempts: p.prior.as_ref().map_or(0, |x| x.attempts) + 1,
                finished_ns: finished,
            })?;
            report.job_rows_written += 1;
        }
        Ok(())
    })?;
    ids.flush(&store)?;
    phase_ms.insert("export".to_owned(), t.elapsed().as_millis() as u64);
    report.artifacts_checked = ids.checked;
    report.artifacts_hashed = ids.hashed;
    report.artifact_bytes_hashed = ids.bytes_hashed;
    report.phase_ms = phase_ms;
    report.elapsed_ms = t0.elapsed().as_millis() as u64;
    if cut {
        return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
            budget_kind: "max-modules".to_owned(),
            limit: cfg.limit.unwrap_or(0) as u64,
            counted_as: format!(
                "export jobs finished and recorded (exported {}, failed {}, pending {})",
                report.exported,
                report.failed.values().sum::<usize>(),
                report.pending_remaining
            ),
            declarations_processed: report.records_total,
            total_expr_nodes: 0,
            unique_dag_nodes: 0,
            input_bytes_read: 0,
            elapsed_ms: report.elapsed_ms,
        }));
    }
    Ok(MathematicalOutcome::Accepted(report))
}
