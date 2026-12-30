//! SQLite state for `aleph-ir sync` (schema `aleph_ir.sync-store/v1`).
//!
//! AuthorityEffect: None.
//!
//! Replaces the Python `run_state.json` rewrite-per-module pattern and
//! the `Inventory.scan` re-walk-and-re-hash pattern with transactional
//! rows. One writer: the calling thread. Readers of facts never see a
//! half-written row (each fact row is one statement inside a
//! transaction), and the closure pass commits in one transaction
//! together with the run's `complete` mark.

use crate::infrastructure::source_scan::FileFacts;
use crate::infrastructure::sqlite_ffi::SqliteDb;
use crate::outcome::EngineError;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::path::Path;

pub const SYNC_STORE_SCHEMA: &str = "aleph_ir.sync-store/v1";

const SCHEMA_SQL: &str = "
CREATE TABLE IF NOT EXISTS sync_meta(key TEXT PRIMARY KEY, value TEXT NOT NULL);
CREATE TABLE IF NOT EXISTS sync_file(
  path TEXT PRIMARY KEY,
  size INTEGER NOT NULL,
  mtime_ns INTEGER NOT NULL,
  hashed_at_ns INTEGER NOT NULL,
  sha256 TEXT NOT NULL,
  module TEXT NOT NULL,
  module_canon TEXT NOT NULL,
  is_lean INTEGER NOT NULL,
  imports_json TEXT NOT NULL,
  side_imports_json TEXT NOT NULL,
  modifiers_json TEXT NOT NULL,
  anomalies INTEGER NOT NULL,
  parser_version TEXT NOT NULL);
CREATE INDEX IF NOT EXISTS sync_file_module ON sync_file(module_canon);
CREATE TABLE IF NOT EXISTS sync_closure(
  path TEXT PRIMARY KEY,
  fingerprint TEXT NOT NULL,
  certificate TEXT NOT NULL,
  status TEXT NOT NULL,
  reasons_json TEXT NOT NULL,
  edges_json TEXT NOT NULL,
  updated_run INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS export_job(
  path TEXT PRIMARY KEY,
  module TEXT NOT NULL,
  fingerprint TEXT NOT NULL,
  exporter_sha256 TEXT NOT NULL,
  settings TEXT NOT NULL,
  olean_size INTEGER,
  olean_mtime_ns INTEGER,
  olean_sha256 TEXT,
  state TEXT NOT NULL,
  reason TEXT NOT NULL,
  exit_code INTEGER,
  records INTEGER NOT NULL,
  receipts INTEGER NOT NULL,
  shard TEXT,
  shard_sha256 TEXT,
  shard_bytes INTEGER NOT NULL,
  stderr_tail TEXT NOT NULL,
  elapsed_ms INTEGER NOT NULL,
  attempts INTEGER NOT NULL,
  finished_ns INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS sync_run(
  run_id INTEGER PRIMARY KEY AUTOINCREMENT,
  started_ns INTEGER NOT NULL,
  finished_ns INTEGER,
  state TEXT NOT NULL,
  report_json TEXT);
";

/// Stored stat facts used for the reuse decision.
#[derive(Clone, Debug)]
pub struct StoredStat {
    pub size: i64,
    pub mtime_ns: i64,
    pub hashed_at_ns: i64,
    pub parser_version: String,
}

/// Stored closure value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoredClosure {
    pub fingerprint: String,
    pub certificate: String,
    pub status: String,
    pub reasons_json: String,
    pub edges_json: String,
}

/// Inputs of the dependency graph for one stored file.
#[derive(Clone, Debug)]
pub struct GraphFacts {
    pub path: String,
    pub sha256: String,
    pub module_canon: String,
    pub is_lean: bool,
    pub imports: Vec<String>,
    pub anomalies: usize,
}

pub struct SyncStore {
    db: SqliteDb,
}

fn json_str<T: serde::Serialize>(v: &T) -> Result<String, EngineError> {
    serde_json::to_string(v).map_err(|e| EngineError::new("serialization-error", e.to_string()))
}

impl SyncStore {
    pub fn open(path: &Path) -> Result<Self, EngineError> {
        let db = SqliteDb::open(path)?;
        db.exec(SCHEMA_SQL)?;
        Ok(Self { db })
    }

    pub fn meta(&self, key: &str) -> Result<Option<String>, EngineError> {
        let mut st = self
            .db
            .prepare("SELECT value FROM sync_meta WHERE key=?1")?;
        st.bind_text(1, key)?;
        Ok(if st.step()? {
            Some(st.col_text(0))
        } else {
            None
        })
    }

    pub fn set_meta(&self, key: &str, value: &str) -> Result<(), EngineError> {
        let mut st = self
            .db
            .prepare("INSERT INTO sync_meta(key,value) VALUES(?1,?2) ON CONFLICT(key) DO UPDATE SET value=excluded.value")?;
        st.bind_text(1, key)?;
        st.bind_text(2, value)?;
        st.step()?;
        Ok(())
    }

    pub fn begin_run(&self, started_ns: i64) -> Result<i64, EngineError> {
        let tx = self.db.begin_immediate()?;
        let mut st = self
            .db
            .prepare("INSERT INTO sync_run(started_ns, state) VALUES(?1, 'running')")?;
        st.bind_i64(1, started_ns)?;
        st.step()?;
        drop(st);
        let id = self.db.last_insert_rowid();
        tx.commit()?;
        Ok(id)
    }

    pub fn end_run_budget(
        &self,
        run_id: i64,
        finished_ns: i64,
        report: &str,
    ) -> Result<(), EngineError> {
        let mut st = self.db.prepare(
            "UPDATE sync_run SET finished_ns=?2, state='budget-exhausted', report_json=?3 WHERE run_id=?1",
        )?;
        st.bind_i64(1, run_id)?;
        st.bind_i64(2, finished_ns)?;
        st.bind_text(3, report)?;
        st.step()?;
        Ok(())
    }

    pub fn stored_stats(&self) -> Result<HashMap<String, StoredStat>, EngineError> {
        let mut out = HashMap::new();
        let mut st = self
            .db
            .prepare("SELECT path, size, mtime_ns, hashed_at_ns, parser_version FROM sync_file")?;
        while st.step()? {
            out.insert(
                st.col_text(0),
                StoredStat {
                    size: st.col_i64(1),
                    mtime_ns: st.col_i64(2),
                    hashed_at_ns: st.col_i64(3),
                    parser_version: st.col_text(4),
                },
            );
        }
        Ok(out)
    }

    /// Write one batch of fact rows in one transaction.
    pub fn write_facts(
        &self,
        facts: &[FileFacts],
        hashed_at_ns: i64,
        parser_version: &str,
    ) -> Result<usize, EngineError> {
        if facts.is_empty() {
            return Ok(0);
        }
        let tx = self.db.begin_immediate()?;
        let mut st = self.db.prepare(
            "INSERT INTO sync_file(path,size,mtime_ns,hashed_at_ns,sha256,module,module_canon,is_lean,\
             imports_json,side_imports_json,modifiers_json,anomalies,parser_version) \
             VALUES(?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11,?12,?13) \
             ON CONFLICT(path) DO UPDATE SET size=excluded.size, mtime_ns=excluded.mtime_ns, \
             hashed_at_ns=excluded.hashed_at_ns, sha256=excluded.sha256, module=excluded.module, \
             module_canon=excluded.module_canon, is_lean=excluded.is_lean, \
             imports_json=excluded.imports_json, side_imports_json=excluded.side_imports_json, \
             modifiers_json=excluded.modifiers_json, anomalies=excluded.anomalies, \
             parser_version=excluded.parser_version",
        )?;
        for f in facts {
            st.reset()?;
            st.bind_text(1, &f.rel)?;
            st.bind_i64(2, f.size)?;
            st.bind_i64(3, f.mtime_ns)?;
            st.bind_i64(4, hashed_at_ns)?;
            st.bind_text(5, &f.sha256)?;
            st.bind_text(6, &f.module)?;
            st.bind_text(7, &f.module_canon)?;
            st.bind_i64(8, i64::from(f.is_lean))?;
            st.bind_text(9, &json_str(&f.imports)?)?;
            st.bind_text(10, &json_str(&f.side_imports)?)?;
            st.bind_text(11, &json_str(&f.modifiers)?)?;
            st.bind_i64(12, f.anomalies as i64)?;
            st.bind_text(13, parser_version)?;
            st.step()?;
        }
        drop(st);
        tx.commit()?;
        Ok(facts.len())
    }

    /// Graph inputs only (DB read, no source-file read): path, sha256,
    /// module identity key, Lean flag, Lean import targets, anomaly count.
    pub fn load_graph_facts(&self) -> Result<Vec<GraphFacts>, EngineError> {
        let mut out = Vec::new();
        let mut st = self.db.prepare(
            "SELECT path,sha256,module_canon,is_lean,imports_json,anomalies FROM sync_file ORDER BY path",
        )?;
        while st.step()? {
            let imports: Vec<String> = serde_json::from_str(&st.col_text(4))
                .map_err(|e| EngineError::new("sync-store-corrupt", e.to_string()))?;
            out.push(GraphFacts {
                path: st.col_text(0),
                sha256: st.col_text(1),
                module_canon: st.col_text(2),
                is_lean: st.col_i64(3) != 0,
                imports,
                anomalies: usize::try_from(st.col_i64(5)).unwrap_or(0),
            });
        }
        Ok(out)
    }

    /// Closure pass commit, one transaction: delete vanished paths, write
    /// only closures that differ from the stored row (point lookup, no
    /// full load), compute `state_digest` by streaming the joined state,
    /// mark the run complete with the report `finish` builds.
    pub fn commit_closures<I, F>(
        &self,
        run_id: i64,
        deleted: &[String],
        closures: I,
        finished_ns: i64,
        finish: F,
    ) -> Result<String, EngineError>
    where
        I: IntoIterator<Item = Result<(String, StoredClosure), EngineError>>,
        F: FnOnce(usize, usize, &str) -> Result<String, EngineError>,
    {
        let tx = self.db.begin_immediate()?;
        let (written, unchanged, digest) = {
            let mut del_f = self.db.prepare("DELETE FROM sync_file WHERE path=?1")?;
            let mut del_c = self.db.prepare("DELETE FROM sync_closure WHERE path=?1")?;
            for p in deleted {
                del_f.reset()?;
                del_f.bind_text(1, p)?;
                del_f.step()?;
                del_c.reset()?;
                del_c.bind_text(1, p)?;
                del_c.step()?;
            }
            drop(del_f);
            drop(del_c);
            let mut get = self.db.prepare(
                "SELECT fingerprint,certificate,status,reasons_json,edges_json FROM sync_closure WHERE path=?1",
            )?;
            let mut up = self.db.prepare(
                "INSERT INTO sync_closure(path,fingerprint,certificate,status,reasons_json,edges_json,updated_run) \
                 VALUES(?1,?2,?3,?4,?5,?6,?7) ON CONFLICT(path) DO UPDATE SET fingerprint=excluded.fingerprint, \
                 certificate=excluded.certificate, status=excluded.status, reasons_json=excluded.reasons_json, \
                 edges_json=excluded.edges_json, updated_run=excluded.updated_run",
            )?;
            let (mut written, mut unchanged) = (0usize, 0usize);
            for item in closures {
                let (p, c) = item?;
                get.reset()?;
                get.bind_text(1, &p)?;
                let same = if get.step()? {
                    StoredClosure {
                        fingerprint: get.col_text(0),
                        certificate: get.col_text(1),
                        status: get.col_text(2),
                        reasons_json: get.col_text(3),
                        edges_json: get.col_text(4),
                    } == c
                } else {
                    false
                };
                if same {
                    unchanged += 1;
                    continue;
                }
                up.reset()?;
                up.bind_text(1, &p)?;
                up.bind_text(2, &c.fingerprint)?;
                up.bind_text(3, &c.certificate)?;
                up.bind_text(4, &c.status)?;
                up.bind_text(5, &c.reasons_json)?;
                up.bind_text(6, &c.edges_json)?;
                up.bind_i64(7, run_id)?;
                up.step()?;
                written += 1;
            }
            drop(get);
            drop(up);
            (written, unchanged, self.state_digest()?)
        };
        let report = finish(written, unchanged, &digest)?;
        {
            let mut st = self.db.prepare(
                "UPDATE sync_run SET finished_ns=?2, state='complete', report_json=?3 WHERE run_id=?1",
            )?;
            st.bind_i64(1, run_id)?;
            st.bind_i64(2, finished_ns)?;
            st.bind_text(3, &report)?;
            st.step()?;
        }
        tx.commit()?;
        Ok(report)
    }

    /// SHA-256 over the joined fact+closure state in path order. Excludes
    /// stat facts and timestamps, so an interrupted-then-resumed run and an
    /// uninterrupted run over the same bytes give the same digest. A fact
    /// row without a closure (or the reverse) is an error.
    pub fn state_digest(&self) -> Result<String, EngineError> {
        let mut st = self.db.prepare(
            "SELECT f.path,f.sha256,f.module,f.is_lean,f.imports_json,f.side_imports_json,f.modifiers_json,\
             f.anomalies,c.fingerprint,c.certificate,c.status,c.reasons_json \
             FROM sync_file f LEFT JOIN sync_closure c USING(path) ORDER BY f.path",
        )?;
        let mut h = Sha256::new();
        let mut rows = 0usize;
        while st.step()? {
            if st.col_opt_text(8).is_none() {
                return Err(EngineError::new(
                    "sync-state-incomplete",
                    format!("fact row {} has no closure", st.col_text(0)),
                ));
            }
            for col in 0..12 {
                if col > 0 {
                    h.update(b"\t");
                }
                h.update(st.col_text(col).as_bytes());
            }
            h.update(b"\n");
            rows += 1;
        }
        drop(st);
        let mut st = self.db.prepare("SELECT COUNT(*) FROM sync_closure")?;
        st.step()?;
        let closures = usize::try_from(st.col_i64(0)).unwrap_or(0);
        if closures != rows {
            return Err(EngineError::new(
                "sync-state-incomplete",
                format!("{rows} fact rows but {closures} closure rows"),
            ));
        }
        Ok(format!("{:x}", h.finalize()))
    }

    /// Lean modules of the last complete sync with their closure
    /// fingerprint, in path order.
    pub fn lean_modules(&self) -> Result<Vec<(String, String, String)>, EngineError> {
        let mut st = self.db.prepare(
            "SELECT f.path, f.module, c.fingerprint FROM sync_file f JOIN sync_closure c USING(path) \
             WHERE f.is_lean=1 ORDER BY f.path",
        )?;
        let mut out = Vec::new();
        while st.step()? {
            out.push((st.col_text(0), st.col_text(1), st.col_text(2)));
        }
        Ok(out)
    }

    pub fn has_complete_run(&self) -> Result<bool, EngineError> {
        let mut st = self
            .db
            .prepare("SELECT COUNT(*) FROM sync_run WHERE state='complete'")?;
        st.step()?;
        Ok(st.col_i64(0) > 0)
    }

    pub fn export_jobs(&self) -> Result<HashMap<String, ExportJobRow>, EngineError> {
        let mut st = self.db.prepare(
            "SELECT path,fingerprint,exporter_sha256,settings,olean_size,olean_mtime_ns,olean_sha256,state,\
             shard,shard_sha256,attempts,records,shard_bytes FROM export_job",
        )?;
        let mut out = HashMap::new();
        while st.step()? {
            out.insert(
                st.col_text(0),
                ExportJobRow {
                    fingerprint: st.col_text(1),
                    exporter_sha256: st.col_text(2),
                    settings: st.col_text(3),
                    olean_size: st.col_opt_i64(4),
                    olean_mtime_ns: st.col_opt_i64(5),
                    olean_sha256: st.col_opt_text(6),
                    state: st.col_text(7),
                    shard: st.col_opt_text(8),
                    shard_sha256: st.col_opt_text(9),
                    attempts: st.col_i64(10),
                    records: usize::try_from(st.col_i64(11)).unwrap_or(0),
                    shard_bytes: u64::try_from(st.col_i64(12)).unwrap_or(0),
                },
            );
        }
        Ok(out)
    }

    /// One job outcome, one autocommit statement: O(1) writes per module.
    pub fn record_export_job(&self, row: &ExportJobWrite<'_>) -> Result<(), EngineError> {
        let mut st = self.db.prepare(
            "INSERT INTO export_job(path,module,fingerprint,exporter_sha256,settings,olean_size,olean_mtime_ns,\
             olean_sha256,state,reason,exit_code,records,receipts,shard,shard_sha256,shard_bytes,stderr_tail,\
             elapsed_ms,attempts,finished_ns) VALUES(?1,?2,?3,?4,?5,?6,?7,?8,?9,?10,?11,?12,?13,?14,?15,?16,?17,?18,?19,?20) \
             ON CONFLICT(path) DO UPDATE SET module=excluded.module, fingerprint=excluded.fingerprint, \
             exporter_sha256=excluded.exporter_sha256, settings=excluded.settings, olean_size=excluded.olean_size, \
             olean_mtime_ns=excluded.olean_mtime_ns, olean_sha256=excluded.olean_sha256, state=excluded.state, \
             reason=excluded.reason, exit_code=excluded.exit_code, records=excluded.records, \
             receipts=excluded.receipts, shard=excluded.shard, shard_sha256=excluded.shard_sha256, \
             shard_bytes=excluded.shard_bytes, stderr_tail=excluded.stderr_tail, elapsed_ms=excluded.elapsed_ms, \
             attempts=excluded.attempts, finished_ns=excluded.finished_ns",
        )?;
        st.bind_text(1, row.path)?;
        st.bind_text(2, row.module)?;
        st.bind_text(3, row.fingerprint)?;
        st.bind_text(4, row.exporter_sha256)?;
        st.bind_text(5, row.settings)?;
        st.bind_opt_i64(6, row.olean_size)?;
        st.bind_opt_i64(7, row.olean_mtime_ns)?;
        st.bind_opt_text(8, row.olean_sha256)?;
        st.bind_text(9, row.state)?;
        st.bind_text(10, row.reason)?;
        st.bind_opt_i64(11, row.exit_code.map(i64::from))?;
        st.bind_i64(12, row.records as i64)?;
        st.bind_i64(13, row.receipts as i64)?;
        st.bind_opt_text(14, row.shard)?;
        st.bind_opt_text(15, row.shard_sha256)?;
        st.bind_i64(16, row.shard_bytes as i64)?;
        st.bind_text(17, row.stderr_tail)?;
        st.bind_i64(18, row.elapsed_ms as i64)?;
        st.bind_i64(19, row.attempts)?;
        st.bind_i64(20, row.finished_ns)?;
        st.step()?;
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub struct ExportJobRow {
    pub fingerprint: String,
    pub exporter_sha256: String,
    pub settings: String,
    pub olean_size: Option<i64>,
    pub olean_mtime_ns: Option<i64>,
    pub olean_sha256: Option<String>,
    pub state: String,
    pub shard: Option<String>,
    pub shard_sha256: Option<String>,
    pub attempts: i64,
    pub records: usize,
    pub shard_bytes: u64,
}

pub struct ExportJobWrite<'a> {
    pub path: &'a str,
    pub module: &'a str,
    pub fingerprint: &'a str,
    pub exporter_sha256: &'a str,
    pub settings: &'a str,
    pub olean_size: Option<i64>,
    pub olean_mtime_ns: Option<i64>,
    pub olean_sha256: Option<&'a str>,
    pub state: &'a str,
    pub reason: &'a str,
    pub exit_code: Option<i32>,
    pub records: usize,
    pub receipts: usize,
    pub shard: Option<&'a str>,
    pub shard_sha256: Option<&'a str>,
    pub shard_bytes: u64,
    pub stderr_tail: &'a str,
    pub elapsed_ms: u64,
    pub attempts: i64,
    pub finished_ns: i64,
}
