//! `aleph-ir sync --root <dir> --db <db>`: incremental, parallel,
//! crash-safe source inventory in Rust (TARGET 005).
//!
//! AuthorityEffect: None. Fingerprints are `dep-fp/v1` invalidation
//! indexes, not certificates of compilation or proof. Import facts are a
//! syntactic header parse, not elaborator-verified.
//!
//! Incremental rule: a stored fact row is reused without reading the file
//! when size, mtime (ns) and parser version are unchanged AND the mtime is
//! at least `RACY_WINDOW_NS` older than the start of the run that hashed
//! it (the "racy timestamp" rule: a write landing in the same timestamp
//! tick as the hash would otherwise be invisible). `--verify-all` re-reads
//! every file. Trusting (size, mtime) outside the racy window is an
//! ASSUMED property of the filesystem, stated in every report.
//!
//! Crash safety: fact rows are committed in batches; each row is correct
//! on its own (it records the bytes it hashed). The closure pass, the
//! deletion reconciliation and the run's `complete` mark commit together
//! in one transaction. A run killed at any point leaves the previous
//! complete closure state plus some newer fact rows; the next run reuses
//! those rows and reaches the same state (`state_digest`) as an
//! uninterrupted run.
//!
//! Publication (ALEPHIR_REFACTOR_005 F01): the database is *published*
//! only while its newest `sync_run` row is `complete`. A run marks itself
//! `running` before its first fact batch, so an interrupted or budget-
//! stopped run leaves the database unpublished (facts newer than
//! closures), and consumers (`export-pool`) refuse it until a later run
//! completes.
//!
//! Ownership (F05): the whole run holds `<db>.owner.lock`; a second
//! `sync` or an `export-pool` on the same database refuses with
//! `store-busy` instead of interleaving fact batches or publication.

use crate::domain::import_header::IMPORT_PARSER_VERSION;
use crate::domain::inventory::{
    canon_module, fingerprint_dependencies, module_components, FingerprintNode,
    DEPENDENCY_FINGERPRINT_VERSION,
};
use crate::infrastructure::owner_lock::{db_lock_path, resolve_db_path, OwnerLock};
use crate::infrastructure::source_scan::{is_lean_path, read_facts, walk_tree, FileFacts};
use crate::infrastructure::sync_store::{
    StoredClosure, SyncStore, STATE_DIGEST_ENCODING, SYNC_STORE_SCHEMA,
};
use crate::outcome::{
    EngineError, EngineResult, MathematicalOutcome, PartialReceipt, RefusalReason,
};
use rayon::prelude::*;
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

pub const SYNC_REPORT_SCHEMA: &str = "aleph_ir.sync-report/v1";
/// Two seconds: covers FAT/exFAT 2 s mtime granularity and coarse NFS.
pub const RACY_WINDOW_NS: i64 = 2_000_000_000;

#[derive(Clone, Debug)]
pub struct SyncConfig {
    pub root: PathBuf,
    pub module_root: Option<PathBuf>,
    pub db: PathBuf,
    pub jobs: Option<usize>,
    pub max_reads: Option<usize>,
    pub verify_all: bool,
    pub batch: usize,
}

#[derive(Clone, Debug, Serialize, PartialEq, Eq, Default)]
pub struct EdgeCounts {
    pub resolved: usize,
    pub ambiguous: usize,
    pub external: usize,
    pub missing: usize,
    pub unsupported: usize,
}

#[derive(Clone, Debug, Serialize)]
pub struct SyncReport {
    pub schema: String,
    pub store_schema: String,
    pub run_id: i64,
    pub root: String,
    pub module_root: String,
    pub root_id: String,
    pub files_seen: usize,
    pub lean_files_seen: usize,
    pub files_read: usize,
    pub bytes_read: u64,
    pub files_reused: usize,
    pub racy_rereads: usize,
    pub fact_rows_written: usize,
    pub fact_write_transactions: usize,
    pub closure_rows_written: usize,
    pub closure_rows_unchanged: usize,
    pub deleted: usize,
    pub closure_status: BTreeMap<String, usize>,
    pub import_edges: EdgeCounts,
    pub dependency_edge_visits: usize,
    pub dependency_node_computations: usize,
    pub parallel_jobs: usize,
    pub state_digest: String,
    pub state_digest_encoding: String,
    pub incremental_scope: String,
    pub import_parser_version: String,
    pub dependency_fingerprint_version: String,
    pub import_extraction: String,
    pub reuse_rule: String,
    pub elapsed_ms: u64,
    pub phase_ms: BTreeMap<String, u64>,
}

fn now_ns() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| i64::try_from(d.as_nanos()).unwrap_or(i64::MAX))
        .unwrap_or(0)
}

fn realpath(p: &Path) -> Result<PathBuf, EngineError> {
    std::fs::canonicalize(p)
        .map_err(|e| EngineError::new("io-error", format!("{}: {e}", p.display())))
}

fn path_str(p: &Path) -> String {
    p.to_string_lossy().replace('\\', "/")
}

/// Python `root_id_of`: SHA-256 of the real root path string.
fn root_id(root_real: &Path) -> String {
    format!(
        "{:x}",
        Sha256::digest(root_real.to_string_lossy().as_bytes())
    )
}

/// Does a stored row stand for the file as walked, without reading it?
pub fn reusable(
    stored_size: i64,
    stored_mtime: i64,
    hashed_at: i64,
    stored_parser: &str,
    size: i64,
    mtime: i64,
) -> bool {
    stored_size == size
        && stored_mtime == mtime
        && stored_parser == IMPORT_PARSER_VERSION
        && size >= 0
        && mtime.saturating_add(RACY_WINDOW_NS) <= hashed_at
}

struct Resolver<'a> {
    index: HashMap<&'a str, Vec<&'a str>>,
    mod_real: &'a Path,
    probe_cache: HashMap<String, &'static str>,
}

impl Resolver<'_> {
    /// Port of `Inventory._import_status` plus the lean-hit target choice
    /// of `_refresh_fingerprints`.
    fn edge(&mut self, raw: &str) -> (String, String, Option<String>) {
        let key = canon_module(raw);
        let hits = self.index.get(key.as_str()).cloned().unwrap_or_default();
        if hits.len() > 1 {
            return (key, "ambiguous".into(), None);
        }
        if hits.len() == 1 {
            if is_lean_path(hits[0]) {
                return (key, "resolved".into(), Some(hits[0].to_owned()));
            }
            return (key, "unsupported".into(), None);
        }
        if let Some(status) = self.probe_cache.get(&key) {
            return (key, (*status).into(), None);
        }
        let comps = module_components(&key);
        let status = if comps.is_empty() {
            "unsupported"
        } else {
            let mut denoted = self.mod_real.to_path_buf();
            for c in &comps {
                denoted.push(c);
            }
            let mut s = denoted.into_os_string();
            s.push(".lean");
            if Path::new(&s).is_file() {
                "external"
            } else if self.mod_real.join(&comps[0]).is_dir() {
                "missing"
            } else {
                "external"
            }
        };
        self.probe_cache.insert(key.clone(), status);
        (key, status.into(), None)
    }
}

fn js<T: Serialize>(v: &T) -> Result<String, EngineError> {
    serde_json::to_string(v).map_err(|e| EngineError::new("serialization-error", e.to_string()))
}

pub fn run_sync(cfg: &SyncConfig) -> EngineResult<SyncReport> {
    let t0 = Instant::now();
    let mut phase_ms = BTreeMap::new();
    let root_real = realpath(&cfg.root)?;
    if !root_real.is_dir() {
        return Err(EngineError::new("not-a-directory", path_str(&root_real)));
    }
    let mod_real = match &cfg.module_root {
        Some(m) => realpath(m)?,
        None => root_real.clone(),
    };
    let Ok(prefix_path) = root_real.strip_prefix(&mod_real) else {
        return Ok(MathematicalOutcome::Refused(RefusalReason::new(
            "module-root-must-contain-root",
            format!(
                "{} is not under {}",
                path_str(&root_real),
                path_str(&mod_real)
            ),
        )));
    };
    let module_prefix = path_str(prefix_path);

    if let Some(parent) = cfg.db.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent)
                .map_err(|e| EngineError::new("io-error", format!("{}: {e}", parent.display())))?;
        }
    }
    let db_path = resolve_db_path(&cfg.db)?;
    let lock_path = db_lock_path(&db_path);
    let _owner = match OwnerLock::try_acquire(&lock_path, "sync")? {
        Ok(lock) => lock,
        Err(holder) => {
            return Ok(MathematicalOutcome::Refused(RefusalReason::new(
                "store-busy",
                format!(
                    "{} is owned by another live process ({holder}); retry when it finishes",
                    lock_path.display()
                ),
            )))
        }
    };
    let store = SyncStore::open(&db_path)?;
    let db_real = db_path.clone();
    let mut exclude = vec![db_real.clone()];
    for suffix in ["-wal", "-shm", "-journal", ".owner.lock"] {
        let mut s = db_real.clone().into_os_string();
        s.push(suffix);
        exclude.push(PathBuf::from(s));
    }

    let rid = root_id(&root_real);
    let mod_str = path_str(&mod_real);
    match (store.meta("root_id")?, store.meta("module_root")?) {
        (Some(r), _) if r != rid => {
            return Ok(MathematicalOutcome::Refused(RefusalReason::new(
                "sync-root-mismatch",
                format!(
                "database belongs to root_id {r}; this root is {rid}. Use one database per root"
            ),
            )))
        }
        (_, Some(m)) if m != mod_str => {
            return Ok(MathematicalOutcome::Refused(RefusalReason::new(
                "sync-module-root-mismatch",
                format!("database module root {m}; requested {mod_str}"),
            )))
        }
        _ => {}
    }
    store.set_meta("schema", SYNC_STORE_SCHEMA)?;
    store.set_meta("root_id", &rid)?;
    store.set_meta("root", &path_str(&root_real))?;
    store.set_meta("module_root", &mod_str)?;

    let started_ns = now_ns();
    let run_id = store.begin_run(started_ns)?;

    // Phase 1: walk (stat only).
    let t = Instant::now();
    let walked = walk_tree(&root_real, &exclude)?;
    // The walk list and the file-facts index are held in memory (about
    // 300 bytes a file); file contents are read in chunks and written to
    // the store per chunk, so only the index can push past the cap.
    crate::infrastructure::memory_cap::guard("sync: tree walk")?;
    phase_ms.insert("walk".to_owned(), t.elapsed().as_millis() as u64);

    // Phase 2: decide reads.
    let t = Instant::now();
    let stored = store.stored_stats()?;
    let mut to_read: Vec<&str> = Vec::new();
    let mut racy_rereads = 0usize;
    for w in &walked {
        let reuse = !cfg.verify_all
            && stored.get(&w.rel).is_some_and(|s| {
                let ok = reusable(
                    s.size,
                    s.mtime_ns,
                    s.hashed_at_ns,
                    &s.parser_version,
                    w.size,
                    w.mtime_ns,
                );
                if !ok
                    && s.size == w.size
                    && s.mtime_ns == w.mtime_ns
                    && s.parser_version == IMPORT_PARSER_VERSION
                {
                    racy_rereads += 1;
                }
                ok
            });
        if !reuse {
            to_read.push(&w.rel);
        }
    }
    let files_reused = walked.len() - to_read.len();

    // Phase 3: parallel read/hash/parse, single batched writer.
    let jobs = cfg.jobs.unwrap_or_else(rayon::current_num_threads).max(1);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(jobs)
        .build()
        .map_err(|e| EngineError::new("thread-pool-error", e.to_string()))?;
    let batch = cfg.batch.max(1);
    let mut files_read = 0usize;
    let mut bytes_read = 0u64;
    let mut fact_rows_written = 0usize;
    let mut fact_write_transactions = 0usize;
    let mut pos = 0usize;
    while pos < to_read.len() {
        let mut take = batch.min(to_read.len() - pos);
        if let Some(limit) = cfg.max_reads {
            if files_read >= limit {
                let receipt = PartialReceipt {
                    budget_kind: "max-reads".to_owned(),
                    limit: limit as u64,
                    counted_as: "source-files-read-and-committed".to_owned(),
                    declarations_processed: files_read,
                    total_expr_nodes: 0,
                    unique_dag_nodes: 0,
                    input_bytes_read: usize::try_from(bytes_read).unwrap_or(usize::MAX),
                    elapsed_ms: t0.elapsed().as_millis() as u64,
                };
                let report = serde_json::to_string(&receipt)
                    .map_err(|e| EngineError::new("serialization-error", e.to_string()))?;
                store.end_run_budget(run_id, now_ns(), &report)?;
                return Ok(MathematicalOutcome::BudgetExhausted(receipt));
            }
            take = take.min(limit - files_read);
        }
        crate::infrastructure::memory_cap::guard("sync: reading files")?;
        let chunk = &to_read[pos..pos + take];
        let results: Vec<Result<FileFacts, EngineError>> = pool.install(|| {
            chunk
                .par_iter()
                .map(|rel| read_facts(&root_real, &module_prefix, rel))
                .collect()
        });
        let mut facts = Vec::with_capacity(results.len());
        for r in results {
            facts.push(r?);
        }
        for f in &facts {
            bytes_read += f.bytes_read;
        }
        files_read += facts.len();
        fact_rows_written += store.write_facts(&facts, started_ns, IMPORT_PARSER_VERSION)?;
        fact_write_transactions += 1;
        pos += take;
    }
    phase_ms.insert(
        "read_hash_parse_write".to_owned(),
        t.elapsed().as_millis() as u64,
    );

    // Phase 4: closure over the stored facts (no source reads).
    let files_seen = walked.len();
    let seen: HashSet<String> = walked.into_iter().map(|w| w.rel).collect();
    drop(stored);
    let t = Instant::now();
    let mut all = store.load_graph_facts()?;
    let deleted: Vec<String> = all
        .iter()
        .filter(|f| !seen.contains(&f.path))
        .map(|f| f.path.clone())
        .collect();
    all.retain(|f| seen.contains(&f.path));
    drop(seen);
    if all.len() != files_seen {
        return Err(EngineError::new(
            "sync-facts-incomplete",
            format!(
                "{files_seen} paths walked but {} fact rows present",
                all.len()
            ),
        ));
    }
    crate::infrastructure::memory_cap::guard("sync: building the import index")?;
    let lean_files_seen = all.iter().filter(|f| f.is_lean).count();
    let mut index: HashMap<&str, Vec<&str>> = HashMap::new();
    for f in &all {
        index
            .entry(f.module_canon.as_str())
            .or_default()
            .push(f.path.as_str());
    }
    let mut resolver = Resolver {
        index,
        mod_real: &mod_real,
        probe_cache: HashMap::new(),
    };
    let mut edge_counts = EdgeCounts::default();
    let mut nodes: BTreeMap<String, FingerprintNode> = BTreeMap::new();
    for f in &all {
        let mut edges = Vec::with_capacity(f.imports.len());
        for raw in &f.imports {
            let e = resolver.edge(raw);
            match e.1.as_str() {
                "resolved" => edge_counts.resolved += 1,
                "ambiguous" => edge_counts.ambiguous += 1,
                "external" => edge_counts.external += 1,
                "missing" => edge_counts.missing += 1,
                _ => edge_counts.unsupported += 1,
            }
            edges.push(e);
        }
        nodes.insert(
            f.path.clone(),
            FingerprintNode {
                source_digest: f.sha256.clone(),
                edges,
                certifiable: f.is_lean,
                incomplete_reasons: if f.anomalies > 0 {
                    vec!["import-parse-anomaly".to_owned()]
                } else {
                    Vec::new()
                },
            },
        );
    }
    drop(resolver);
    drop(all);
    let graph = fingerprint_dependencies(&nodes)?;
    let mut closure_status: BTreeMap<String, usize> = BTreeMap::new();
    for value in graph.values.values() {
        *closure_status.entry(value.status.clone()).or_default() += 1;
    }
    phase_ms.insert("closure".to_owned(), t.elapsed().as_millis() as u64);

    let mut report = SyncReport {
        schema: SYNC_REPORT_SCHEMA.to_owned(),
        store_schema: SYNC_STORE_SCHEMA.to_owned(),
        run_id,
        root: path_str(&root_real),
        module_root: mod_str,
        root_id: rid,
        files_seen,
        lean_files_seen,
        files_read,
        bytes_read,
        files_reused,
        racy_rereads,
        fact_rows_written,
        fact_write_transactions,
        closure_rows_written: 0,
        closure_rows_unchanged: 0,
        deleted: deleted.len(),
        closure_status,
        import_edges: edge_counts,
        dependency_edge_visits: graph.edge_visits,
        dependency_node_computations: graph.node_computations,
        parallel_jobs: jobs,
        state_digest: String::new(),
        state_digest_encoding: STATE_DIGEST_ENCODING.to_owned(),
        incremental_scope: "source reads and fact/closure row writes are incremental; \
                            the closure computation traverses the whole stored dependency graph"
            .to_owned(),
        import_parser_version: IMPORT_PARSER_VERSION.to_owned(),
        dependency_fingerprint_version: DEPENDENCY_FINGERPRINT_VERSION.to_owned(),
        import_extraction: "syntactic-header-parse; not elaborator-verified".to_owned(),
        reuse_rule: "size+mtime_ns+parser_version unchanged and mtime older than hash run start by 2 s; \
                     otherwise re-read and SHA-256 (ASSUMED: content change moves size or mtime outside that window)"
            .to_owned(),
        elapsed_ms: 0,
        phase_ms,
    };
    let t = Instant::now();
    let closures = graph.values.iter().map(|(path, value)| {
        Ok((
            path.clone(),
            StoredClosure {
                fingerprint: value.fingerprint.clone(),
                certificate: value.certificate.clone(),
                status: value.status.clone(),
                reasons_json: js(&value.reasons)?,
                edges_json: js(&nodes[path].edges)?,
            },
        ))
    });
    let mut finished = report.clone();
    store.commit_closures(
        run_id,
        &deleted,
        closures,
        now_ns(),
        |written, unchanged, digest| {
            finished.closure_rows_written = written;
            finished.closure_rows_unchanged = unchanged;
            finished.state_digest = digest.to_owned();
            finished.elapsed_ms = t0.elapsed().as_millis() as u64;
            js(&finished)
        },
    )?;
    report = finished;
    report
        .phase_ms
        .insert("commit".to_owned(), t.elapsed().as_millis() as u64);
    report.elapsed_ms = t0.elapsed().as_millis() as u64;
    Ok(MathematicalOutcome::Accepted(report))
}
