//! `aleph-ir export-pool`: parallel native `aleph-export-ir` workers over
//! the Lean modules of a `sync` database, with per-module job state in
//! SQLite (TARGET 005; replaces the serial Python `worker.py` loop and the
//! `run_state.json` rewrite per module).
//!
//! AuthorityEffect: None. A `done` job means: the exporter exited 0, every
//! stdout line is a JSON record of that module, exactly one export receipt
//! line came back, and the shard was renamed into place. It does not mean
//! the receipt validates, that every declaration was exported, or that the
//! records are faithful. Those checks belong to the receipt validator and
//! ingest.
//!
//! Write pattern: workers never touch SQLite. The calling thread is the
//! only writer and writes one row per finished job, so a run over N
//! modules writes O(N) rows once, never an O(N) state file per module.
//! A job is current (skipped without running) when its row is `done` for
//! the same closure fingerprint, exporter digest, settings and `.olean`
//! identity, and its shard file exists.

use crate::domain::inventory::module_components;
use crate::infrastructure::export_runner::{
    run_export_job, ExportJob, ExportSettings, JobResult, JobState,
};
use crate::infrastructure::sync_store::{ExportJobRow, ExportJobWrite, SyncStore};
use crate::outcome::{
    EngineError, EngineResult, MathematicalOutcome, PartialReceipt, RefusalReason,
};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const EXPORT_POOL_REPORT_SCHEMA: &str = "aleph_ir.export-pool-report/v1";

#[derive(Clone, Debug)]
pub struct ExportPoolConfig {
    pub sync_db: PathBuf,
    pub olean_root: PathBuf,
    pub out_dir: PathBuf,
    pub exporter: PathBuf,
    pub jobs: usize,
    pub include_proofs: bool,
    pub max_decls: Option<usize>,
    pub timeout_s: u64,
    pub path_prefix: Option<String>,
    pub limit: Option<usize>,
    pub retry_failed: bool,
}

#[derive(Clone, Debug, Serialize, Default)]
pub struct ExportPoolReport {
    pub schema: String,
    pub exporter_path: String,
    pub exporter_sha256: String,
    pub settings: String,
    pub parallel_jobs: usize,
    pub modules_considered: usize,
    pub current_skipped: usize,
    pub failed_current_skipped: usize,
    pub rehashed_current: usize,
    pub artifact_missing: usize,
    pub exported: usize,
    pub failed: BTreeMap<String, usize>,
    pub records_total: usize,
    pub shard_bytes_total: u64,
    pub job_rows_written: usize,
    pub stale_tmp_removed: usize,
    pub pending_remaining: usize,
    pub elapsed_ms: u64,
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

fn sha256_file(path: &Path) -> Result<String, EngineError> {
    let mut f = fs::File::open(path)
        .map_err(|e| EngineError::new("io-error", format!("{}: {e}", path.display())))?;
    let mut h = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f
            .read(&mut buf)
            .map_err(|e| EngineError::new("io-error", format!("{}: {e}", path.display())))?;
        if n == 0 {
            break;
        }
        h.update(&buf[..n]);
    }
    Ok(format!("{:x}", h.finalize()))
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

/// Shard location: content-free, filesystem-safe name from the source path.
pub fn shard_rel(path: &str) -> String {
    let h = format!("{:x}", Sha256::digest(path.as_bytes()));
    format!("shards/{}/{}.jsonl", &h[..2], h)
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

struct Pending {
    path: String,
    module: String,
    fingerprint: String,
    olean: PathBuf,
    olean_size: i64,
    olean_mtime_ns: i64,
    shard_rel: String,
    prior: Option<ExportJobRow>,
}

enum WorkerMsg {
    /// `.olean` digest equals the stored one; no exporter run needed.
    Current(Pending, String),
    Ran(Pending, String, JobResult),
    HashFailed(Pending, EngineError),
}

pub fn run_export_pool(cfg: &ExportPoolConfig) -> EngineResult<ExportPoolReport> {
    let t0 = Instant::now();
    let store = SyncStore::open(&cfg.sync_db)?;
    if !store.has_complete_run()? {
        return Ok(MathematicalOutcome::Refused(RefusalReason::new(
            "sync-required",
            "run `aleph-ir sync` to completion on this database first",
        )));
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
    let exporter_sha = sha256_file(&cfg.exporter)?;
    let settings = format!(
        "include_proofs={};max={}",
        cfg.include_proofs,
        cfg.max_decls
            .map_or("default".to_owned(), |m| m.to_string())
    );
    fs::create_dir_all(&cfg.out_dir).map_err(|e| EngineError::new("io-error", e.to_string()))?;
    let mut report = ExportPoolReport {
        schema: EXPORT_POOL_REPORT_SCHEMA.to_owned(),
        exporter_path: cfg.exporter.to_string_lossy().into_owned(),
        exporter_sha256: exporter_sha.clone(),
        settings: settings.clone(),
        parallel_jobs: cfg.jobs.max(1),
        stale_tmp_removed: remove_stale_tmp(&cfg.out_dir.join("shards")),
        non_claims: vec![
            "done = exit 0, well-formed records of the module, one receipt line, shard in place"
                .into(),
            "export receipts and provenance are not validated here".into(),
            "declaration completeness and record fidelity are not checked here".into(),
        ],
        ..Default::default()
    };

    let modules = store.lean_modules()?;
    let jobs_known = store.export_jobs()?;
    let mut pending: Vec<Pending> = Vec::new();
    let now = now_ns();
    for (path, module, fingerprint) in modules {
        if let Some(prefix) = &cfg.path_prefix {
            if !path.starts_with(prefix.as_str()) {
                continue;
            }
        }
        report.modules_considered += 1;
        let olean = olean_path(&cfg.olean_root, &module);
        let prior = jobs_known.get(&path).cloned();
        let Ok(meta) = fs::metadata(&olean) else {
            report.artifact_missing += 1;
            let unchanged = prior
                .as_ref()
                .is_some_and(|p| p.state == "artifact-missing" && p.fingerprint == fingerprint);
            if !unchanged {
                store.record_export_job(&ExportJobWrite {
                    path: &path,
                    module: &module,
                    fingerprint: &fingerprint,
                    exporter_sha256: &exporter_sha,
                    settings: &settings,
                    olean_size: None,
                    olean_mtime_ns: None,
                    olean_sha256: None,
                    state: "artifact-missing",
                    reason: "olean-not-found",
                    exit_code: None,
                    records: 0,
                    receipts: 0,
                    shard: None,
                    shard_sha256: None,
                    shard_bytes: 0,
                    stderr_tail: &olean.to_string_lossy(),
                    elapsed_ms: 0,
                    attempts: prior.as_ref().map_or(0, |p| p.attempts),
                    finished_ns: now,
                })?;
                report.job_rows_written += 1;
            }
            continue;
        };
        let size = i64::try_from(meta.len()).unwrap_or(i64::MAX);
        let mtime = crate::infrastructure::source_scan::mtime_ns(&meta);
        let rel = shard_rel(&path);
        if let Some(p) = &prior {
            let same_key = p.fingerprint == fingerprint
                && p.exporter_sha256 == exporter_sha
                && p.settings == settings;
            let same_stat = p.olean_size == Some(size) && p.olean_mtime_ns == Some(mtime);
            if same_key && same_stat {
                if p.state == "done"
                    && p.shard
                        .as_deref()
                        .is_some_and(|s| cfg.out_dir.join(s).is_file())
                {
                    report.current_skipped += 1;
                    continue;
                }
                if p.state == "failed" && !cfg.retry_failed {
                    report.failed_current_skipped += 1;
                    continue;
                }
            }
        }
        pending.push(Pending {
            path,
            module,
            fingerprint,
            olean,
            olean_size: size,
            olean_mtime_ns: mtime,
            shard_rel: rel,
            prior,
        });
    }

    let mut cut = false;
    if let Some(limit) = cfg.limit {
        if pending.len() > limit {
            report.pending_remaining = pending.len() - limit;
            pending.truncate(limit);
            cut = true;
        }
    }

    let settings_run = ExportSettings {
        exporter: cfg.exporter.clone(),
        lean_path: cfg.olean_root.to_string_lossy().into_owned(),
        include_proofs: cfg.include_proofs,
        max_decls: cfg.max_decls,
        timeout: Duration::from_secs(cfg.timeout_s.max(1)),
    };
    let queue = Arc::new(Mutex::new(pending.into_iter().rev().collect::<Vec<_>>()));
    let (tx, rx) = mpsc::channel::<WorkerMsg>();
    let out_dir = cfg.out_dir.clone();
    let exporter_sha_w = exporter_sha.clone();
    let settings_w = settings.clone();
    std::thread::scope(|scope| -> Result<(), EngineError> {
        for _ in 0..cfg.jobs.max(1) {
            let queue = Arc::clone(&queue);
            let tx = tx.clone();
            let run_cfg = settings_run.clone();
            let out_dir = out_dir.clone();
            let exporter_sha = exporter_sha_w.clone();
            let settings = settings_w.clone();
            scope.spawn(move || loop {
                let next = queue.lock().ok().and_then(|mut q| q.pop());
                let Some(p) = next else { break };
                let msg = match sha256_file(&p.olean) {
                    Err(e) => WorkerMsg::HashFailed(p, e),
                    Ok(olean_sha) => {
                        let unchanged = p.prior.as_ref().is_some_and(|r| {
                            r.state == "done"
                                && r.fingerprint == p.fingerprint
                                && r.exporter_sha256 == exporter_sha
                                && r.settings == settings
                                && r.olean_sha256.as_deref() == Some(olean_sha.as_str())
                                && r.shard
                                    .as_deref()
                                    .is_some_and(|s| out_dir.join(s).is_file())
                        });
                        if unchanged {
                            WorkerMsg::Current(p, olean_sha)
                        } else {
                            let job = ExportJob {
                                path: p.path.clone(),
                                module: p.module.clone(),
                                olean: p.olean.clone(),
                                shard: out_dir.join(&p.shard_rel),
                            };
                            let res = run_export_job(&job, &run_cfg);
                            WorkerMsg::Ran(p, olean_sha, res)
                        }
                    }
                };
                if tx.send(msg).is_err() {
                    break;
                }
            });
        }
        drop(tx);
        // Single writer: one row per finished job.
        for msg in rx {
            let finished = now_ns();
            match msg {
                WorkerMsg::Current(p, olean_sha) => {
                    report.rehashed_current += 1;
                    let prior = p.prior.as_ref();
                    store.record_export_job(&ExportJobWrite {
                        path: &p.path,
                        module: &p.module,
                        fingerprint: &p.fingerprint,
                        exporter_sha256: &exporter_sha,
                        settings: &settings,
                        olean_size: Some(p.olean_size),
                        olean_mtime_ns: Some(p.olean_mtime_ns),
                        olean_sha256: Some(&olean_sha),
                        state: "done",
                        reason: "olean-rehashed-unchanged",
                        exit_code: Some(0),
                        records: prior.map_or(0, |r| r.records),
                        receipts: 1,
                        shard: prior.and_then(|r| r.shard.as_deref()),
                        shard_sha256: prior.and_then(|r| r.shard_sha256.as_deref()),
                        shard_bytes: prior.map_or(0, |r| r.shard_bytes),
                        stderr_tail: "",
                        elapsed_ms: 0,
                        attempts: prior.map_or(0, |r| r.attempts),
                        finished_ns: finished,
                    })?;
                }
                WorkerMsg::HashFailed(p, e) => {
                    *report.failed.entry(e.code.clone()).or_default() += 1;
                    store.record_export_job(&ExportJobWrite {
                        path: &p.path,
                        module: &p.module,
                        fingerprint: &p.fingerprint,
                        exporter_sha256: &exporter_sha,
                        settings: &settings,
                        olean_size: Some(p.olean_size),
                        olean_mtime_ns: Some(p.olean_mtime_ns),
                        olean_sha256: None,
                        state: "failed",
                        reason: &e.code,
                        exit_code: None,
                        records: 0,
                        receipts: 0,
                        shard: None,
                        shard_sha256: None,
                        shard_bytes: 0,
                        stderr_tail: &e.detail,
                        elapsed_ms: 0,
                        attempts: p.prior.as_ref().map_or(0, |r| r.attempts) + 1,
                        finished_ns: finished,
                    })?;
                }
                WorkerMsg::Ran(p, olean_sha, r) => {
                    report.sum_job_ms += r.elapsed_ms;
                    report.max_job_ms = report.max_job_ms.max(r.elapsed_ms);
                    let (state, reason) = match &r.state {
                        JobState::Done => {
                            report.exported += 1;
                            report.records_total += r.records;
                            report.shard_bytes_total += r.shard_bytes;
                            ("done", "exported".to_owned())
                        }
                        JobState::Failed(code) => {
                            *report.failed.entry(code.clone()).or_default() += 1;
                            ("failed", code.clone())
                        }
                    };
                    let done = state == "done";
                    store.record_export_job(&ExportJobWrite {
                        path: &p.path,
                        module: &p.module,
                        fingerprint: &p.fingerprint,
                        exporter_sha256: &exporter_sha,
                        settings: &settings,
                        olean_size: Some(p.olean_size),
                        olean_mtime_ns: Some(p.olean_mtime_ns),
                        olean_sha256: Some(&olean_sha),
                        state,
                        reason: &reason,
                        exit_code: r.exit_code,
                        records: r.records,
                        receipts: r.receipts,
                        shard: done.then_some(p.shard_rel.as_str()),
                        shard_sha256: done.then_some(r.shard_sha256.as_str()),
                        shard_bytes: r.shard_bytes,
                        stderr_tail: &r.stderr_tail,
                        elapsed_ms: r.elapsed_ms,
                        attempts: p.prior.as_ref().map_or(0, |x| x.attempts) + 1,
                        finished_ns: finished,
                    })?;
                }
            }
            report.job_rows_written += 1;
        }
        Ok(())
    })?;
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
