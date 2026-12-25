#![allow(unsafe_code)] // Minimal RAII wrapper over bundled libsqlite3-sys C FFI.

//! Persistent SQLite store (`SCHEMA_VERSION = 4` compatible with `aleph_ir/index.py`).
//!
//! AuthorityEffect: None.
//!
//! Uses `libsqlite3-sys` (bundled C SQLite 3.x) directly via a minimal RAII wrapper
//! because `rusqlite` is not present in the local offline Cargo cache. Domain types
//! in `expr.rs` and `outcome.rs` remain strictly safe and independent of SQLite.
//!
//! Version separation:
//! - Storage schema version: `PRAGMA user_version = 4` (`SCHEMA_VERSION`).
//! - Expression representation version: `expr-node-v2` (`REPRESENTATION_VERSION`).
//! - Corpus contract version: `export-ir-v1` (`CORPUS_CONTRACT_VERSION`).
//!
//! Safety invariants for `unsafe` inside this module:
//! - Connection ownership: `SqliteDb` owns a single non-null `sqlite3*` (closed once
//!   in `Drop`). It contains a raw pointer, so it is neither `Send` nor `Sync`.
//! - Statement ownership & lifetime: `Stmt<'a>` borrows `&'a SqliteDb`, guaranteeing
//!   `sqlite3_finalize` runs before `sqlite3_close` even on early `?` returns or panics.
//! - Bound string lifetime: `bind_text` checks `i32::try_from(val.len())` and passes
//!   `SQLITE_TRANSIENT` so SQLite copies the buffer immediately.
//! - Null/UTF-8 handling: column getters check `sqlite3_column_type` / null pointers
//!   and decode text with `from_utf8_lossy`.
//! - Transaction cleanup: `TxGuard<'a>` rolls back any active transaction in `Drop`
//!   unless `commit()` succeeded.
//! - Threading: single-threaded synchronous access per `SqliteDb` handle.
//!
//! Invariants:
//! - WAL mode + foreign keys ON + `busy_timeout=5000` + explicit transactions.
//! - Refuses pre-existing databases with `PRAGMA user_version != 4` (never migrates in place).
//! - Immutable `expr_node` rows: `INSERT OR IGNORE` + full structural check on key match.
//! - `exact_key`, `type_key`, `skeleton_key`, and `head_constant` match `aleph_ir/ir.py`.
//! - Safe interruption/restart: batched commits + idempotent active declaration uniqueness.

use crate::expr::{
    canonical_json, compute_structural_sig, extract_dep_names, read_bounded_line, Budget,
    ExprInterner, InternStop, LineRead,
};
use crate::outcome::{
    EngineError, EngineResult, MathematicalOutcome, PartialReceipt, RefusalReason,
};
use libsqlite3_sys as ffi;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeSet, HashMap};
use std::ffi::{CStr, CString};
use std::io::BufRead;
use std::os::raw::{c_char, c_int};
use std::path::Path;
use std::ptr;
use std::time::Instant;

pub const SCHEMA_VERSION: i32 = 4;
pub const CORPUS_CONTRACT_VERSION: &str = "export-ir-v1";

const SCHEMA_SQL: &str = r#"
CREATE TABLE IF NOT EXISTS inventory(
  id INTEGER PRIMARY KEY, path TEXT, sha256 TEXT, git_blob TEXT,
  repo_revision TEXT, package TEXT, module TEXT,
  pinned_toolchain TEXT, checked_toolchain TEXT,
  classification TEXT, record_json TEXT,
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(path, sha256, evidence_version));
CREATE TABLE IF NOT EXISTS module_build(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, package TEXT NOT NULL DEFAULT '',
  source_sha256 TEXT NOT NULL DEFAULT '',
  import_closure_digest TEXT NOT NULL DEFAULT '',
  pinned_toolchain TEXT, checked_toolchain TEXT NOT NULL DEFAULT '',
  compile_status TEXT NOT NULL DEFAULT 'not_attempted',
  extraction_status TEXT NOT NULL DEFAULT 'not_attempted',
  attempt_seq INTEGER NOT NULL DEFAULT 1,
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  UNIQUE(module, package, source_sha256, import_closure_digest,
         checked_toolchain, evidence_version, attempt_seq));
CREATE TABLE IF NOT EXISTS expr_node(
  id INTEGER PRIMARY KEY, node_key TEXT NOT NULL UNIQUE,
  tag TEXT, scalars_json TEXT, child_ids_json TEXT,
  child_keys_json TEXT, child_pos_json TEXT);
CREATE TABLE IF NOT EXISTS declaration(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, name TEXT NOT NULL,
  kind TEXT, owner TEXT NOT NULL DEFAULT '',
  universe_count INTEGER, level_params_json TEXT,
  exact_key TEXT, type_key TEXT, skeleton_key TEXT, head_constant TEXT,
  type_root INTEGER REFERENCES expr_node(id),
  body_root INTEGER REFERENCES expr_node(id),
  record_json TEXT, module_build_id INTEGER REFERENCES module_build(id),
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0);
CREATE UNIQUE INDEX IF NOT EXISTS decl_identity_active ON declaration(
  module, name, owner, exact_key, COALESCE(module_build_id, 0),
  evidence_version) WHERE stale=0 AND superseded_by IS NULL;
CREATE INDEX IF NOT EXISTS decl_type_key ON declaration(type_key, id);
CREATE INDEX IF NOT EXISTS decl_skel ON declaration(skeleton_key, id);
CREATE INDEX IF NOT EXISTS decl_module ON declaration(module, id);
CREATE INDEX IF NOT EXISTS decl_name ON declaration(name, id);
CREATE INDEX IF NOT EXISTS decl_exact ON declaration(exact_key, id) WHERE body_root IS NOT NULL;
CREATE INDEX IF NOT EXISTS decl_body_root ON declaration(body_root, id) WHERE body_root IS NOT NULL;
CREATE TABLE IF NOT EXISTS law_candidate(
  id INTEGER PRIMARY KEY,
  decl_id INTEGER NOT NULL REFERENCES declaration(id),
  law_kind TEXT, detail_json TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  UNIQUE(decl_id, law_kind, detail_json, owner, evidence_version));
CREATE TABLE IF NOT EXISTS checked_edge(
  id INTEGER PRIMARY KEY,
  src_decl INTEGER NOT NULL REFERENCES declaration(id),
  dst_decl INTEGER NOT NULL REFERENCES declaration(id),
  relation TEXT, theorem_name TEXT NOT NULL DEFAULT '',
  environment TEXT NOT NULL DEFAULT '',
  proposition_json TEXT, contract_json TEXT, scope_json TEXT,
  hypotheses_json TEXT, substitution_json TEXT, proof_artifact_json TEXT,
  env_manifest_json TEXT, environment_kind TEXT,
  evidence_key TEXT NOT NULL UNIQUE,
  evidence_complete INTEGER NOT NULL DEFAULT 0,
  incomplete_reasons_json TEXT NOT NULL DEFAULT '[]',
  axiom_audit_json TEXT, owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0);
CREATE INDEX IF NOT EXISTS checked_edge_pair
  ON checked_edge(src_decl, dst_decl, id);
CREATE TABLE IF NOT EXISTS counterexample(
  id INTEGER PRIMARY KEY,
  src_decl INTEGER NOT NULL REFERENCES declaration(id),
  dst_decl INTEGER NOT NULL REFERENCES declaration(id),
  witness_json TEXT, scope TEXT NOT NULL DEFAULT '',
  owner TEXT NOT NULL DEFAULT '',
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  UNIQUE(src_decl, dst_decl, witness_json, scope, owner, evidence_version));
CREATE TABLE IF NOT EXISTS corpus_snapshot(
  id INTEGER PRIMARY KEY,
  snapshot_digest TEXT NOT NULL,
  compiler_identity TEXT NOT NULL DEFAULT '',
  exporter_identity TEXT NOT NULL DEFAULT '',
  representation_version TEXT NOT NULL DEFAULT 'expr-node-v2',
  corpus_contract_version TEXT NOT NULL DEFAULT 'export-ir-v1',
  proof_body_policy TEXT NOT NULL DEFAULT 'unknown',
  source_manifest_json TEXT NOT NULL DEFAULT '{}',
  records_seen INTEGER NOT NULL DEFAULT 0,
  records_inserted INTEGER NOT NULL DEFAULT 0,
  status TEXT NOT NULL DEFAULT 'complete',
  UNIQUE(snapshot_digest, compiler_identity, exporter_identity));
CREATE TABLE IF NOT EXISTS corpus_declaration_export(
  decl_id INTEGER NOT NULL REFERENCES declaration(id),
  policy_sha256 TEXT NOT NULL,
  PRIMARY KEY(decl_id, policy_sha256));
CREATE TABLE IF NOT EXISTS decl_dep(
  decl_id INTEGER NOT NULL REFERENCES declaration(id),
  target_name TEXT NOT NULL,
  slot TEXT NOT NULL,
  UNIQUE(decl_id, target_name, slot));
CREATE INDEX IF NOT EXISTS decl_dep_target ON decl_dep(target_name, decl_id);
CREATE INDEX IF NOT EXISTS decl_dep_decl ON decl_dep(decl_id, slot);
CREATE TABLE IF NOT EXISTS decl_structural_sig(
  decl_id INTEGER PRIMARY KEY REFERENCES declaration(id),
  conclusion_head TEXT,
  pi_depth INTEGER NOT NULL DEFAULT 0,
  coercion_depth INTEGER NOT NULL DEFAULT 0,
  stripped_type_key TEXT NOT NULL,
  coercion_stripped_key TEXT NOT NULL,
  basis_hint TEXT NOT NULL DEFAULT 'tier3_corpus');
CREATE INDEX IF NOT EXISTS decl_sig_coercion ON decl_structural_sig(coercion_stripped_key, decl_id);
CREATE INDEX IF NOT EXISTS decl_sig_stripped ON decl_structural_sig(stripped_type_key, decl_id);
CREATE INDEX IF NOT EXISTS decl_sig_head ON decl_structural_sig(conclusion_head, decl_id);
"#;

fn sha256_hex(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for byte in digest {
        use std::fmt::Write;
        let _ = write!(&mut out, "{byte:02x}");
    }
    out
}

fn sha_value(v: &Value) -> String {
    sha256_hex(canonical_json(v).as_bytes())
}

/// Match `aleph_ir.ir._name_str`.
pub fn name_str(comps: &Value) -> String {
    match comps {
        Value::Null => String::new(),
        Value::Array(arr) if arr.len() == 2 => {
            let p = name_str(&arr[0]);
            let leaf = match &arr[1] {
                Value::String(s) => s.clone(),
                other => other.to_string(),
            };
            if p.is_empty() {
                leaf
            } else {
                format!("{p}.{leaf}")
            }
        }
        Value::String(s) => s.clone(),
        other => other.to_string(),
    }
}

/// Match `aleph_ir.ir.skeleton`.
pub fn skeleton(tree: &Value) -> Value {
    let Some(arr) = tree.as_array() else {
        return json!(["invalid"]);
    };
    let Some(tag) = arr.first().and_then(Value::as_str) else {
        return json!(["invalid"]);
    };
    match tag {
        "c" if arr.len() >= 2 => json!(["c", name_str(&arr[1])]),
        "@" if arr.len() >= 3 => json!(["@", skeleton(&arr[1]), skeleton(&arr[2])]),
        "lam" | "pi" if arr.len() >= 4 => {
            json!([tag, arr[1], skeleton(&arr[2]), skeleton(&arr[3])])
        }
        "let" if arr.len() >= 5 => {
            json!(["let", skeleton(&arr[2]), skeleton(&arr[3]), skeleton(&arr[4])])
        }
        "proj" if arr.len() >= 4 => json!(["proj", name_str(&arr[1]), arr[2], skeleton(&arr[3])]),
        "v" if arr.len() >= 2 => json!(["v", arr[1]]),
        "sort" => json!(["sort"]),
        "nat" | "str" => json!([tag]),
        other => json!([other]),
    }
}

/// Match `aleph_ir.ir.head_constant`.
pub fn head_constant(mut tree: &Value) -> Option<String> {
    loop {
        let arr = tree.as_array()?;
        match arr.first().and_then(Value::as_str)? {
            "@" if arr.len() >= 2 => tree = &arr[1],
            "c" if arr.len() >= 2 => return Some(name_str(&arr[1])),
            _ => return None,
        }
    }
}

/// Match `aleph_ir.ir.exact_key`.
pub fn exact_key(universe_count: i64, type_tree: &Value, body_tree: Option<&Value>) -> String {
    let body = body_tree.cloned().unwrap_or(Value::Null);
    sha_value(&json!([universe_count, type_tree, body]))
}

/// Match `aleph_ir.ir.type_key`.
pub fn type_key(universe_count: i64, type_tree: &Value) -> String {
    sha_value(&json!([universe_count, type_tree]))
}

/// Match `aleph_ir.ir.skeleton_key`.
pub fn skeleton_key(universe_count: i64, type_tree: &Value) -> String {
    sha_value(&json!([universe_count, skeleton(type_tree)]))
}

// --- Minimal RAII SQLite wrapper -------------------------------------------

struct SqliteDb {
    raw: *mut ffi::sqlite3,
}

impl Drop for SqliteDb {
    fn drop(&mut self) {
        if !self.raw.is_null() {
            unsafe {
                ffi::sqlite3_close(self.raw);
            }
            self.raw = ptr::null_mut();
        }
    }
}

impl SqliteDb {
    fn open(path: &Path) -> Result<Self, EngineError> {
        let c_path = CString::new(path.to_string_lossy().as_bytes())
            .map_err(|_| EngineError::new("invalid-db-path", "path contains NUL byte"))?;
        let mut raw: *mut ffi::sqlite3 = ptr::null_mut();
        let rc = unsafe { ffi::sqlite3_open(c_path.as_ptr(), &mut raw) };
        if rc != ffi::SQLITE_OK {
            let msg = if raw.is_null() {
                format!("sqlite3_open rc={rc}")
            } else {
                let err = unsafe {
                    CStr::from_ptr(ffi::sqlite3_errmsg(raw))
                        .to_string_lossy()
                        .into_owned()
                };
                unsafe {
                    ffi::sqlite3_close(raw);
                }
                err
            };
            return Err(EngineError::new("sqlite-open-error", msg));
        }
        let db = Self { raw };
        db.exec("PRAGMA journal_mode=WAL;")?;
        db.exec("PRAGMA foreign_keys=ON;")?;
        db.exec("PRAGMA busy_timeout=5000;")?;
        Ok(db)
    }

    fn errmsg(&self) -> String {
        unsafe {
            CStr::from_ptr(ffi::sqlite3_errmsg(self.raw))
                .to_string_lossy()
                .into_owned()
        }
    }

    fn exec(&self, sql: &str) -> Result<(), EngineError> {
        let c_sql = CString::new(sql)
            .map_err(|_| EngineError::new("sqlite-error", "SQL contains NUL byte"))?;
        let mut err_ptr: *mut c_char = ptr::null_mut();
        let rc = unsafe { ffi::sqlite3_exec(self.raw, c_sql.as_ptr(), None, ptr::null_mut(), &mut err_ptr) };
        if rc != ffi::SQLITE_OK {
            let msg = if !err_ptr.is_null() {
                let s = unsafe { CStr::from_ptr(err_ptr).to_string_lossy().into_owned() };
                unsafe { ffi::sqlite3_free(err_ptr as *mut _) };
                s
            } else {
                self.errmsg()
            };
            return Err(EngineError::new("sqlite-exec-error", msg));
        }
        Ok(())
    }

    fn prepare(&self, sql: &str) -> Result<Stmt<'_>, EngineError> {
        let c_sql = CString::new(sql)
            .map_err(|_| EngineError::new("sqlite-error", "SQL contains NUL byte"))?;
        let mut stmt: *mut ffi::sqlite3_stmt = ptr::null_mut();
        let rc = unsafe { ffi::sqlite3_prepare_v2(self.raw, c_sql.as_ptr(), -1, &mut stmt, ptr::null_mut()) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-prepare-error", self.errmsg()));
        }
        Ok(Stmt { raw: stmt, db: self })
    }

    fn init_schema(&self) -> Result<(), RefusalOrError> {
        let tx = self.begin_immediate().map_err(RefusalOrError::Err)?;
        let has_core = {
            let mut st = self
                .prepare("SELECT COUNT(*) FROM sqlite_master WHERE type='table' AND name IN ('expr_node','declaration','module_build')")
                .map_err(RefusalOrError::Err)?;
            match st.step().map_err(RefusalOrError::Err)? {
                true => st.col_i64(0) > 0,
                false => false,
            }
        };
        let version = {
            let mut st = self.prepare("PRAGMA user_version").map_err(RefusalOrError::Err)?;
            match st.step().map_err(RefusalOrError::Err)? {
                true => st.col_i64(0) as i32,
                false => 0,
            }
        };
        if has_core && version != SCHEMA_VERSION {
            return Err(RefusalOrError::Refused(RefusalReason {
                code: "incompatible-schema-version".to_owned(),
                detail: format!(
                    "database user_version {version} != required {SCHEMA_VERSION}; refusing in-place migration"
                ),
            }));
        }
        self.exec(SCHEMA_SQL).map_err(RefusalOrError::Err)?;
        // Safe additive upgrade for corpus_snapshot tables created before version columns existed.
        self.ensure_snapshot_column(
            "representation_version",
            "TEXT NOT NULL DEFAULT 'expr-node-v2'",
        )
        .map_err(RefusalOrError::Err)?;
        self.ensure_snapshot_column(
            "corpus_contract_version",
            "TEXT NOT NULL DEFAULT 'export-ir-v1'",
        )
        .map_err(RefusalOrError::Err)?;
        self.exec(&format!("PRAGMA user_version={SCHEMA_VERSION};"))
            .map_err(RefusalOrError::Err)?;
        tx.commit().map_err(RefusalOrError::Err)
    }

    fn ensure_snapshot_column(&self, col_name: &str, col_def: &str) -> Result<(), EngineError> {
        let mut st = self.prepare("PRAGMA table_info(corpus_snapshot)")?;
        while st.step()? {
            if st.col_text(1) == col_name {
                return Ok(());
            }
        }
        drop(st);
        self.exec(&format!(
            "ALTER TABLE corpus_snapshot ADD COLUMN {col_name} {col_def};"
        ))
    }

    fn begin_read(&self) -> Result<TxGuard<'_>, EngineError> {
        self.exec("BEGIN;")?;
        Ok(TxGuard { db: self, active: true })
    }

    fn begin_immediate(&self) -> Result<TxGuard<'_>, EngineError> {
        self.exec("BEGIN IMMEDIATE;")?;
        Ok(TxGuard {
            db: self,
            active: true,
        })
    }

    fn changes(&self) -> i32 {
        unsafe { ffi::sqlite3_changes(self.raw) }
    }

    fn last_insert_rowid(&self) -> i64 {
        unsafe { ffi::sqlite3_last_insert_rowid(self.raw) }
    }
}

struct TxGuard<'a> {
    db: &'a SqliteDb,
    active: bool,
}

impl<'a> TxGuard<'a> {
    fn commit(mut self) -> Result<(), EngineError> {
        self.db.exec("COMMIT;")?;
        self.active = false;
        Ok(())
    }
}

impl<'a> Drop for TxGuard<'a> {
    fn drop(&mut self) {
        if self.active {
            let _ = self.db.exec("ROLLBACK;");
            self.active = false;
        }
    }
}

enum RefusalOrError {
    Refused(RefusalReason),
    Err(EngineError),
}

struct Stmt<'a> {
    raw: *mut ffi::sqlite3_stmt,
    db: &'a SqliteDb,
}

impl<'a> Drop for Stmt<'a> {
    fn drop(&mut self) {
        if !self.raw.is_null() {
            unsafe {
                ffi::sqlite3_finalize(self.raw);
            }
            self.raw = ptr::null_mut();
        }
    }
}

impl<'a> Stmt<'a> {
    fn reset(&mut self) -> Result<(), EngineError> {
        let rc = unsafe { ffi::sqlite3_reset(self.raw) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-reset-error", self.db.errmsg()));
        }
        let rc = unsafe { ffi::sqlite3_clear_bindings(self.raw) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-clear-error", self.db.errmsg()));
        }
        Ok(())
    }

    fn bind_text(&mut self, idx: c_int, val: &str) -> Result<(), EngineError> {
        let len = i32::try_from(val.len()).map_err(|_| {
            EngineError::new("sqlite-bind-error", "text length exceeds i32::MAX")
        })?;
        let transient = unsafe { std::mem::transmute::<isize, ffi::sqlite3_destructor_type>(-1) };
        let rc = unsafe {
            ffi::sqlite3_bind_text(
                self.raw,
                idx,
                val.as_ptr() as *const c_char,
                len,
                transient,
            )
        };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-bind-error", self.db.errmsg()));
        }
        Ok(())
    }

    fn bind_opt_text(&mut self, idx: c_int, val: Option<&str>) -> Result<(), EngineError> {
        match val {
            Some(s) => self.bind_text(idx, s),
            None => self.bind_null(idx),
        }
    }

    fn bind_i64(&mut self, idx: c_int, val: i64) -> Result<(), EngineError> {
        let rc = unsafe { ffi::sqlite3_bind_int64(self.raw, idx, val) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-bind-error", self.db.errmsg()));
        }
        Ok(())
    }

    fn bind_opt_i64(&mut self, idx: c_int, val: Option<i64>) -> Result<(), EngineError> {
        match val {
            Some(v) => self.bind_i64(idx, v),
            None => self.bind_null(idx),
        }
    }

    fn bind_null(&mut self, idx: c_int) -> Result<(), EngineError> {
        let rc = unsafe { ffi::sqlite3_bind_null(self.raw, idx) };
        if rc != ffi::SQLITE_OK {
            return Err(EngineError::new("sqlite-bind-error", self.db.errmsg()));
        }
        Ok(())
    }

    fn step(&mut self) -> Result<bool, EngineError> {
        let rc = unsafe { ffi::sqlite3_step(self.raw) };
        if rc == ffi::SQLITE_ROW {
            Ok(true)
        } else if rc == ffi::SQLITE_DONE {
            Ok(false)
        } else {
            Err(EngineError::new("sqlite-step-error", self.db.errmsg()))
        }
    }

    fn col_i64(&self, col: c_int) -> i64 {
        unsafe { ffi::sqlite3_column_int64(self.raw, col) }
    }

    fn col_opt_i64(&self, col: c_int) -> Option<i64> {
        if unsafe { ffi::sqlite3_column_type(self.raw, col) } == ffi::SQLITE_NULL {
            None
        } else {
            Some(self.col_i64(col))
        }
    }

    fn col_text(&self, col: c_int) -> String {
        let ptr = unsafe { ffi::sqlite3_column_text(self.raw, col) };
        if ptr.is_null() {
            return String::new();
        }
        let len = unsafe { ffi::sqlite3_column_bytes(self.raw, col) } as usize;
        let slice = unsafe { std::slice::from_raw_parts(ptr, len) };
        String::from_utf8_lossy(slice).into_owned()
    }

    fn col_opt_text(&self, col: c_int) -> Option<String> {
        if unsafe { ffi::sqlite3_column_type(self.raw, col) } == ffi::SQLITE_NULL {
            None
        } else {
            Some(self.col_text(col))
        }
    }
}

// --- Public request/report types -------------------------------------------

#[derive(Clone, Debug)]
pub struct IngestConfig {
    pub db_path: std::path::PathBuf,
    pub compiler_identity: String,
    pub exporter_identity: String,
    pub proof_body_policy: String,
    pub package: String,
    pub source_sha256: String,
    pub owner: String,
    pub batch_size: usize,
    pub resume: bool,
    pub budget: Budget,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct IngestReport {
    pub db_path: String,
    pub schema_version: i32,
    pub representation_version: String,
    pub corpus_contract_version: String,
    pub snapshot_digest: String,
    pub compiler_identity: String,
    pub exporter_identity: String,
    pub declarations_seen: usize,
    pub declarations_inserted: usize,
    pub declarations_duplicate: usize,
    pub transactions_committed: usize,
    pub unique_dag_nodes_in_run: usize,
    pub total_expr_visits_in_run: usize,
    pub deps_inserted: usize,
    pub sigs_inserted: usize,
    pub elapsed_us: u128,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct FamilyCluster {
    pub key: String,
    pub count: usize,
    pub distinct_modules: usize,
    pub sample_names: Vec<String>,
    #[serde(default)]
    pub sample_decl_ids: Vec<i64>,
    pub classification: String,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DepHub {
    pub target_name: String,
    pub incoming_edges: usize,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct FamilyAnalysisReport {
    pub db_path: String,
    pub total_active_decls: usize,
    pub indexed_sig_decls: usize,
    pub missing_sig_decls: usize,
    pub index_coverage_complete: bool,
    pub thm_def_count: usize,
    pub old_head_constant_non_null: usize,
    pub conclusion_head_non_null: usize,
    pub with_body_count: usize,
    pub thm_with_body_count: usize,
    pub total_dep_edges: usize,
    pub max_coercion_depth: usize,
    pub basis_hint_counts: std::collections::BTreeMap<String, usize>,
    pub coercion_depth_histogram: std::collections::BTreeMap<String, usize>,
    #[serde(default)]
    pub exact_expression_clusters: Vec<FamilyCluster>,
    #[serde(default)]
    pub shared_body_clusters: Vec<FamilyCluster>,
    pub exact_type_clusters: Vec<FamilyCluster>,
    pub stripped_type_clusters: Vec<FamilyCluster>,
    pub coercion_stripped_clusters: Vec<FamilyCluster>,
    pub top_dep_hubs: Vec<DepHub>,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DepNodeInfo {
    pub node_id: String,
    pub name: String,
    pub status: String,
    pub decl_id: Option<i64>,
    pub module: Option<String>,
    pub package: Option<String>,
    pub checked_toolchain: Option<String>,
    pub environment_sha256: Option<String>,
    pub artifact_sha256: Option<String>,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DepEdge {
    pub from_name: String,
    pub to_name: String,
    pub slot: String,
    pub binding: String,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DepQueryReport {
    pub db_path: String,
    pub root: String,
    pub direction: String,
    pub max_depth: usize,
    pub indexed_sig_decls: usize,
    pub total_active_decls: usize,
    pub index_coverage_complete: bool,
    pub boundary_edges_omitted: usize,
    pub ambiguous_reverse_lookups: usize,
    pub nodes: Vec<String>,
    pub node_details: Vec<DepNodeInfo>,
    pub node_statuses: std::collections::BTreeMap<String, String>,
    pub status_counts: std::collections::BTreeMap<String, usize>,
    pub edges: Vec<DepEdge>,
    pub truncated: bool,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct BackfillReport {
    pub db_path: String,
    pub schema_version: i32,
    pub declarations_scanned: usize,
    pub sigs_inserted: usize,
    pub deps_inserted: usize,
    pub total_active_decls: usize,
    pub indexed_sig_decls: usize,
    pub missing_sig_decls: usize,
    pub index_coverage_complete: bool,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct QueryFilter {
    pub name: Option<String>,
    pub module: Option<String>,
    pub contains: Option<String>,
    pub exact_key: Option<String>,
    pub type_key: Option<String>,
    pub kind: Option<String>,
    pub limit: usize,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DeclarationSummary {
    pub id: i64,
    pub module: String,
    pub name: String,
    pub kind: String,
    pub owner: String,
    pub universe_count: i64,
    pub exact_key: String,
    pub type_key: String,
    pub skeleton_key: String,
    pub head_constant: Option<String>,
    pub checked_toolchain: String,
    pub package: String,
    pub source_sha256: String,
    #[serde(default)]
    pub module_build_id: Option<i64>,
    #[serde(default)]
    pub environment_sha256: Option<String>,
    #[serde(default)]
    pub artifact_sha256: Option<String>,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DeclarationDetail {
    pub summary: DeclarationSummary,
    pub level_params: Vec<String>,
    pub type_tree: Value,
    pub body_tree: Option<Value>,
    pub record_json: String,
    pub verified_round_trip: bool,
}

fn ensure_module_build(
    db: &SqliteDb,
    module: &str,
    package: &str,
    source_sha256: &str,
    checked_toolchain: &str,
    build_scope: &str,
) -> Result<i64, EngineError> {
    let mut ins = db.prepare(
        "INSERT OR IGNORE INTO module_build(module,package,source_sha256,import_closure_digest,checked_toolchain,compile_status,extraction_status,attempt_seq,evidence_version) VALUES(?,?,?,?,?,'assumed_present','extracted',1,1)",
    )?;
    let mut sel = db.prepare(
        "SELECT id FROM module_build WHERE module=? AND package=? AND source_sha256=? AND import_closure_digest=? AND checked_toolchain=? AND evidence_version=1 ORDER BY attempt_seq DESC LIMIT 1",
    )?;
    for st in [&mut ins, &mut sel] {
        st.bind_text(1, module)?;
        st.bind_text(2, package)?;
        st.bind_text(3, source_sha256)?;
        st.bind_text(4, build_scope)?;
        st.bind_text(5, checked_toolchain)?;
    }
    if sel.step()? {
        return Ok(sel.col_i64(0));
    }
    let _ = ins.step()?;
    Ok(db.last_insert_rowid())
}

fn is_sha256(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Version the scope encoding so existing import-closure values cannot be mistaken for it.
const BUILD_SCOPE_PREFIX: &str = "build/v1:";

fn build_scope_parts(scope: &str) -> (Option<String>, Option<String>) {
    scope.strip_prefix(BUILD_SCOPE_PREFIX)
        .and_then(|scope| scope.split_once(':'))
        .map(|(env, artifact)| (Some(env.to_owned()), Some(artifact.to_owned())))
        .unwrap_or_default()
}

const KEY_CACHE_LIMIT: usize = 32_768;

fn persist_interned_subtree<'a>(
    db: &SqliteDb,
    ins_stmt: &mut Stmt<'a>,
    sel_stmt: &mut Stmt<'a>,
    interner: &ExprInterner,
    root_local: usize,
    local_row_cache: &mut std::collections::HashMap<usize, i64>,
    key_row_cache: &mut std::collections::HashMap<String, i64>,
    nodes_inserted: &mut usize,
) -> Result<i64, RefusalOrError> {
    if let Some(&id) = local_row_cache.get(&root_local) {
        return Ok(id);
    }
    let mut stack: Vec<(usize, bool)> = vec![(root_local, false)];
    while let Some((nid, ready)) = stack.pop() {
        if local_row_cache.contains_key(&nid) {
            continue;
        }
        let Some(children) = interner.node_children(nid) else {
            return Err(RefusalOrError::Err(EngineError::new(
                "missing-node",
                format!("local node {nid} missing"),
            )));
        };
        if !ready {
            stack.push((nid, true));
            for &cid in children.iter().rev() {
                if !local_row_cache.contains_key(&cid) {
                    stack.push((cid, false));
                }
            }
            continue;
        }
        let key = interner.node_key(nid).ok_or_else(|| {
            RefusalOrError::Err(EngineError::new("missing-node", format!("key missing for {nid}")))
        })?;
        if let Some(&cached_id) = key_row_cache.get(key) {
            local_row_cache.insert(nid, cached_id);
            continue;
        }
        let Some((tag, scalars, child_pos, child_keys)) = interner.node_wire_parts(nid) else {
            return Err(RefusalOrError::Err(EngineError::new(
                "missing-node",
                format!("wire parts missing for {nid}"),
            )));
        };
        let mut child_ids = Vec::with_capacity(children.len());
        for &cid in children {
            child_ids.push(*local_row_cache.get(&cid).ok_or_else(|| {
                RefusalOrError::Err(EngineError::new(
                    "corrupt-dag",
                    format!("child {cid} not persisted before parent {nid}"),
                ))
            })?);
        }
        let scalars_json = canonical_json(&json!(scalars));
        let child_ids_json = canonical_json(&json!(child_ids));
        let child_keys_json = canonical_json(&json!(child_keys));
        let child_pos_json = canonical_json(&json!(child_pos));
        ins_stmt.reset().map_err(RefusalOrError::Err)?;
        ins_stmt.bind_text(1, key).map_err(RefusalOrError::Err)?;
        ins_stmt.bind_text(2, tag).map_err(RefusalOrError::Err)?;
        ins_stmt.bind_text(3, &scalars_json).map_err(RefusalOrError::Err)?;
        ins_stmt.bind_text(4, &child_ids_json).map_err(RefusalOrError::Err)?;
        ins_stmt.bind_text(5, &child_keys_json).map_err(RefusalOrError::Err)?;
        ins_stmt.bind_text(6, &child_pos_json).map_err(RefusalOrError::Err)?;
        let _ = ins_stmt.step().map_err(RefusalOrError::Err)?;

        let row_id = if db.changes() > 0 {
            // Fast path: newly inserted exact row; skip redundant SELECT.
            *nodes_inserted += 1;
            db.last_insert_rowid()
        } else {
            sel_stmt.reset().map_err(RefusalOrError::Err)?;
            sel_stmt.bind_text(1, key).map_err(RefusalOrError::Err)?;
            if !sel_stmt.step().map_err(RefusalOrError::Err)? {
                return Err(RefusalOrError::Err(EngineError::new(
                    "sqlite-error",
                    format!("expr_node {key} disappeared after insert"),
                )));
            }
            let existing_id = sel_stmt.col_i64(0);
            if sel_stmt.col_text(1) != tag
                || sel_stmt.col_text(2) != scalars_json
                || sel_stmt.col_text(3) != child_ids_json
                || sel_stmt.col_text(4) != child_keys_json
                || sel_stmt.col_text(5) != child_pos_json
            {
                let _ = sel_stmt.reset();
                return Err(RefusalOrError::Refused(RefusalReason {
                    code: "node-key-collision".to_owned(),
                    detail: format!("expr_node key {key} matched differing stored structure"),
                }));
            }
            let _ = sel_stmt.reset();
            existing_id
        };
        if key_row_cache.len() >= KEY_CACHE_LIMIT {
            key_row_cache.clear();
        }
        key_row_cache.insert(key.to_owned(), row_id);
        local_row_cache.insert(nid, row_id);
    }
    Ok(local_row_cache[&root_local])
}

/// Stream ExportIR JSONL into SQLite with batched transactions, duplicate handling,
/// bounded per-declaration interning + bounded key cache, prepared-statement reuse,
/// schema compatibility checks, and safe interruption/restart support.
pub fn ingest_jsonl<R: BufRead>(mut reader: R, cfg: &IngestConfig) -> EngineResult<IngestReport> {
    let started = Instant::now();
    let db = SqliteDb::open(&cfg.db_path)?;
    if let Err(stop) = db.init_schema() {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }

    let mut ins_node_stmt = db.prepare(
        "INSERT OR IGNORE INTO expr_node(node_key,tag,scalars_json,child_ids_json,child_keys_json,child_pos_json) VALUES(?,?,?,?,?,?)",
    )?;
    let mut sel_node_stmt = db.prepare(
        "SELECT id,tag,scalars_json,child_ids_json,child_keys_json,child_pos_json FROM expr_node WHERE node_key=?",
    )?;
    let mut ins_decl_stmt = db.prepare(
        "INSERT OR IGNORE INTO declaration(module,name,kind,owner,universe_count,level_params_json,exact_key,type_key,skeleton_key,head_constant,type_root,body_root,record_json,module_build_id,evidence_version,stale) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,1,0)",
    )?;
    let mut sel_existing_decl_stmt = db.prepare(
        "SELECT id, record_json FROM declaration WHERE module=? AND name=? AND owner=? AND exact_key=? AND COALESCE(module_build_id,0)=? AND evidence_version=1 AND stale=0 AND superseded_by IS NULL LIMIT 1",
    )?;
    let mut ins_sig_stmt = db.prepare(
        "INSERT OR IGNORE INTO decl_structural_sig(decl_id,conclusion_head,pi_depth,coercion_depth,stripped_type_key,coercion_stripped_key,basis_hint) VALUES(?,?,?,?,?,?,?)",
    )?;
    let mut ins_dep_stmt = db.prepare(
        "INSERT OR IGNORE INTO decl_dep(decl_id,target_name,slot) VALUES(?,?,?)",
    )?;

    let mut sel_indexed_deps = prepare_indexed_deps(&db)?;
    let mut del_dep_stmt = db.prepare("DELETE FROM decl_dep WHERE decl_id=?")?;
    let mut repair_record = db.prepare("UPDATE declaration SET record_json=? WHERE id=?")?;

    let mut ins_export = db.prepare(
        "INSERT OR IGNORE INTO corpus_declaration_export(decl_id,policy_sha256) VALUES(?,?)",
    )?;

    let mut key_row_cache: std::collections::HashMap<String, i64> = std::collections::HashMap::new();
    let mut module_cache: HashMap<(String, String, String), i64> = std::collections::HashMap::new();
    let mut line_buf: Vec<u8> = Vec::new();
    let mut hasher = Sha256::new();
    let mut input_bytes_read: usize = 0;
    let mut seen: usize = 0;
    let mut inserted: usize = 0;
    let mut duplicates: usize = 0;
    let mut deps_inserted: usize = 0;
    let mut sigs_inserted: usize = 0;
    let mut total_expr_visits: usize = 0;
    let mut unique_nodes_inserted: usize = 0;
    let mut tx: Option<TxGuard<'_>> = None;
    let mut tx_count: usize = 0;
    let mut transactions_committed: usize = 0;
    let batch_size = cfg.batch_size.max(1);
    let mut line_idx: usize = 0;

    loop {
        if let Some(limit_ms) = cfg.budget.max_time_ms {
            let elapsed_ms = started.elapsed().as_millis() as u64;
            if elapsed_ms >= limit_ms {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_time_ms".to_owned(),
                    limit: limit_ms,
                    counted_as: "completed".to_owned(),
                    declarations_processed: inserted + duplicates,
                    total_expr_nodes: total_expr_visits,
                    unique_dag_nodes: unique_nodes_inserted,
                    input_bytes_read,
                    elapsed_ms,
                }));
            }
        }
        let read_res =
            read_bounded_line(&mut reader, &mut line_buf, cfg.budget.max_record_bytes)
                .map_err(|e| EngineError::new("io-error", format!("line {}: {e}", line_idx + 1)))?;
        line_idx += 1;
        match read_res {
            LineRead::Eof => break,
            LineRead::TooLong(n) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_record_bytes".to_owned(),
                    limit: cfg.budget.max_record_bytes.unwrap_or(0) as u64,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: inserted + duplicates,
                    total_expr_nodes: total_expr_visits,
                    unique_dag_nodes: unique_nodes_inserted,
                    input_bytes_read: input_bytes_read.saturating_add(n),
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            LineRead::Line(()) => {}
        }
        input_bytes_read = input_bytes_read.saturating_add(line_buf.len());
        hasher.update(&line_buf);
        if let Some(limit) = cfg.budget.max_input_bytes {
            if input_bytes_read > limit {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_input_bytes".to_owned(),
                    limit: limit as u64,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: inserted + duplicates,
                    total_expr_nodes: total_expr_visits,
                    unique_dag_nodes: unique_nodes_inserted,
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
        }
        let line = std::str::from_utf8(&line_buf)
            .map_err(|e| EngineError::new("invalid-utf8", format!("line {line_idx}: {e}")))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Some(limit) = cfg.budget.max_decls {
            if seen >= limit {
                if let Some(guard) = tx.take() {
                    guard.commit()?;
                }
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_decls".to_owned(),
                    limit: limit as u64,
                    counted_as: "completed".to_owned(),
                    declarations_processed: seen,
                    total_expr_nodes: total_expr_visits,
                    unique_dag_nodes: unique_nodes_inserted,
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
        }
        let json_limit = cfg.budget.max_expr_depth.map(|d| d.saturating_add(16)).unwrap_or(2048);
        let row: Value = crate::expr::parse_json_bounded(trimmed, json_limit)
            .map_err(|e| EngineError::new("malformed-json", format!("line {line_idx}: {e}")))?;
        let obj = row.as_object().ok_or_else(|| {
            EngineError::new("malformed-record", format!("line {line_idx}: expected JSON object"))
        })?;
        let name = obj.get("name").and_then(Value::as_str).ok_or_else(|| {
            EngineError::new("malformed-record", format!("line {line_idx}: missing string 'name'"))
        })?;
        let module = obj.get("module").and_then(Value::as_str).unwrap_or("");
        let kind = obj.get("kind").and_then(Value::as_str).unwrap_or("unknown");
        let level_params: Vec<String> = obj
            .get("level_params")
            .and_then(Value::as_array)
            .map(|a| a.iter().filter_map(Value::as_str).map(str::to_owned).collect())
            .unwrap_or_default();
        let universe_count = obj
            .get("universe_count")
            .and_then(Value::as_i64)
            .unwrap_or(level_params.len() as i64);
        let type_tree = obj.get("type_tree").ok_or_else(|| {
            EngineError::new("malformed-record", format!("line {line_idx}: missing 'type_tree'"))
        })?;
        let body_tree = obj.get("body_tree").filter(|v| !v.is_null());

        if tx.is_none() {
            tx = Some(db.begin_immediate()?);
            tx_count = 0;
        }

        // Per-declaration interner keeps in-memory NodeShape storage bounded to one declaration.
        let mut decl_interner = ExprInterner::new();
        let mut local_row_cache: std::collections::HashMap<usize, i64> = std::collections::HashMap::new();

        let tid = match decl_interner.intern_with_budget(type_tree, &cfg.budget, Some(started), 0) {
            Ok(id) => id,
            Err(InternStop::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
            Err(InternStop::BudgetHit(bk, lim)) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: bk.to_owned(),
                    limit: lim,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: seen,
                    total_expr_nodes: total_expr_visits + decl_interner.total_visits(),
                    unique_dag_nodes: unique_nodes_inserted,
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
        };
        let bid = if let Some(bt) = body_tree {
            match decl_interner.intern_with_budget(bt, &cfg.budget, Some(started), 0) {
                Ok(id) => Some(id),
                Err(InternStop::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
                Err(InternStop::BudgetHit(bk, lim)) => {
                    return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                        budget_kind: bk.to_owned(),
                        limit: lim,
                        counted_as: "attempted".to_owned(),
                        declarations_processed: seen,
                        total_expr_nodes: total_expr_visits + decl_interner.total_visits(),
                        unique_dag_nodes: unique_nodes_inserted,
                        input_bytes_read,
                        elapsed_ms: started.elapsed().as_millis() as u64,
                    }));
                }
            }
        } else {
            None
        };
        total_expr_visits += decl_interner.total_visits();

        let type_root = match persist_interned_subtree(
            &db,
            &mut ins_node_stmt,
            &mut sel_node_stmt,
            &decl_interner,
            tid,
            &mut local_row_cache,
            &mut key_row_cache,
            &mut unique_nodes_inserted,
        ) {
            Ok(id) => id,
            Err(RefusalOrError::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
            Err(RefusalOrError::Err(e)) => return Err(e),
        };
        let body_root = match bid {
            Some(b) => match persist_interned_subtree(
                &db,
                &mut ins_node_stmt,
                &mut sel_node_stmt,
                &decl_interner,
                b,
                &mut local_row_cache,
                &mut key_row_cache,
                &mut unique_nodes_inserted,
            ) {
                Ok(id) => Some(id),
                Err(RefusalOrError::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
                Err(RefusalOrError::Err(e)) => return Err(e),
            },
            None => None,
        };

        let (source_sha, build_scope, export_policy) = match obj.get("build_provenance") {
            None => (cfg.source_sha256.as_str(), String::new(), None),
            Some(v) => {
                let source = v.get("source_sha256").and_then(Value::as_str).filter(|s| is_sha256(s));
                let environment = v.get("environment_sha256").and_then(Value::as_str).filter(|s| is_sha256(s));
                let artifact = v.get("artifact_sha256").and_then(Value::as_str).filter(|s| is_sha256(s));
                let (Some(source), Some(environment), Some(artifact)) = (source, environment, artifact) else {
                    return Err(EngineError::new("malformed-record", format!("line {line_idx}: incomplete build provenance")));
                };
                let policy = v.get("export_policy_sha256")
                    .map(|value| value.as_str().filter(|s| is_sha256(s)).ok_or_else(|| {
                        EngineError::new("malformed-record", format!("line {line_idx}: invalid export policy digest"))
                    })).transpose()?;
                (source, format!("{BUILD_SCOPE_PREFIX}{environment}:{artifact}"), policy)
            }
        };
        let module_key = (module.to_owned(), source_sha.to_owned(), build_scope);
        let mod_build_id = if let Some(&mid) = module_cache.get(&module_key) {
            mid
        } else {
            let mid = ensure_module_build(&db, module, &cfg.package, source_sha, &cfg.compiler_identity, &module_key.2)?;
            if module_cache.len() >= KEY_CACHE_LIMIT {
                module_cache.clear();
            }
            module_cache.insert(module_key, mid);
            mid
        };

        let ek = exact_key(universe_count, type_tree, body_tree);
        let tk = type_key(universe_count, type_tree);
        let sk = skeleton_key(universe_count, type_tree);
        let hc = head_constant(type_tree);
        let lp_json = canonical_json(&json!(level_params));
        let rec_json = canonical_json(&row);

        ins_decl_stmt.reset()?;
        ins_decl_stmt.bind_text(1, module)?;
        ins_decl_stmt.bind_text(2, name)?;
        ins_decl_stmt.bind_text(3, kind)?;
        ins_decl_stmt.bind_text(4, &cfg.owner)?;
        ins_decl_stmt.bind_i64(5, universe_count)?;
        ins_decl_stmt.bind_text(6, &lp_json)?;
        ins_decl_stmt.bind_text(7, &ek)?;
        ins_decl_stmt.bind_text(8, &tk)?;
        ins_decl_stmt.bind_text(9, &sk)?;
        ins_decl_stmt.bind_opt_text(10, hc.as_deref())?;
        ins_decl_stmt.bind_i64(11, type_root)?;
        ins_decl_stmt.bind_opt_i64(12, body_root)?;
        ins_decl_stmt.bind_text(13, &rec_json)?;
        ins_decl_stmt.bind_i64(14, mod_build_id)?;
        let _ = ins_decl_stmt.step()?;
        let mut deps = record_dep_pairs(&row);
        let decl_id_opt = if db.changes() > 0 {
            inserted += 1;
            Some(db.last_insert_rowid())
        } else {
            duplicates += 1;
            let _ = cfg.resume;
            sel_existing_decl_stmt.reset()?;
            sel_existing_decl_stmt.bind_text(1, module)?;
            sel_existing_decl_stmt.bind_text(2, name)?;
            sel_existing_decl_stmt.bind_text(3, &cfg.owner)?;
            sel_existing_decl_stmt.bind_text(4, &ek)?;
            sel_existing_decl_stmt.bind_i64(5, mod_build_id)?;
            if sel_existing_decl_stmt.step()? {
                let id = sel_existing_decl_stmt.col_i64(0);
                let previous_deps = recorded_dep_pairs(&sel_existing_decl_stmt.col_text(1));
                sel_existing_decl_stmt.reset()?;
                if let Some(previous_deps) = previous_deps {
                    if deps.as_ref().is_some_and(|incoming| incoming != &previous_deps) {
                        return Err(EngineError::new("conflicting-dependency-record",
                            format!("line {line_idx}: dependency record changed for {module}::{name}")));
                    }
                    deps = Some(previous_deps);
                } else if deps.is_some() {
                    repair_record.reset()?;
                    repair_record.bind_text(1, &rec_json)?;
                    repair_record.bind_i64(2, id)?;
                    let _ = repair_record.step()?;
                }
                Some(id)
            } else {
                None
            }
        };
        if let Some(decl_id) = decl_id_opt {
            if let Some(policy) = export_policy {
                ins_export.reset()?;
                ins_export.bind_i64(1, decl_id)?;
                ins_export.bind_text(2, policy)?;
                let _ = ins_export.step()?;
            }
            let sig = compute_structural_sig(type_tree);
            ins_sig_stmt.reset()?;
            ins_sig_stmt.bind_i64(1, decl_id)?;
            ins_sig_stmt.bind_opt_text(2, sig.conclusion_head.as_deref())?;
            ins_sig_stmt.bind_i64(3, sig.pi_depth as i64)?;
            ins_sig_stmt.bind_i64(4, sig.coercion_depth as i64)?;
            ins_sig_stmt.bind_text(5, &sig.stripped_type_key)?;
            ins_sig_stmt.bind_text(6, &sig.coercion_stripped_key)?;
            ins_sig_stmt.bind_text(7, &sig.basis_hint)?;
            let _ = ins_sig_stmt.step()?;
            if db.changes() > 0 {
                sigs_inserted += 1;
            }
            if let Some(deps) = deps {
                let actual = indexed_dep_pairs(&mut sel_indexed_deps, decl_id)?;
                deps_inserted += reconcile_deps(
                    &db, &mut ins_dep_stmt, &mut del_dep_stmt, decl_id, &actual, &deps,
                )?;
            }
        }
        seen += 1;
        tx_count += 1;
        if tx_count >= batch_size {
            if let Some(guard) = tx.take() {
                guard.commit()?;
                transactions_committed += 1;
            }
            tx_count = 0;
        }
    }

    if let Some(guard) = tx.take() {
        guard.commit()?;
        transactions_committed += 1;
    }

    if seen == 0 {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "empty-corpus".to_owned(),
            detail: "input JSONL contained zero declaration records".to_owned(),
        }));
    }

    let snapshot_digest = format!("sha256:{}", sha256_hex(&hasher.finalize()));
    {
        let mut snap = db.prepare(
            "INSERT INTO corpus_snapshot(snapshot_digest,compiler_identity,exporter_identity,representation_version,corpus_contract_version,proof_body_policy,source_manifest_json,records_seen,records_inserted,status) VALUES(?,?,?,?,?,?, '{}', ?, ?, 'complete') ON CONFLICT(snapshot_digest,compiler_identity,exporter_identity) DO UPDATE SET representation_version=excluded.representation_version, corpus_contract_version=excluded.corpus_contract_version, records_seen=excluded.records_seen, records_inserted=excluded.records_inserted, status='complete'",
        )?;
        snap.bind_text(1, &snapshot_digest)?;
        snap.bind_text(2, &cfg.compiler_identity)?;
        snap.bind_text(3, &cfg.exporter_identity)?;
        snap.bind_text(4, crate::expr::REPRESENTATION_VERSION)?;
        snap.bind_text(5, CORPUS_CONTRACT_VERSION)?;
        snap.bind_text(6, &cfg.proof_body_policy)?;
        snap.bind_i64(7, seen as i64)?;
        snap.bind_i64(8, inserted as i64)?;
        let _ = snap.step()?;
    }

    Ok(MathematicalOutcome::Accepted(IngestReport {
        db_path: cfg.db_path.to_string_lossy().into_owned(),
        schema_version: SCHEMA_VERSION,
        representation_version: crate::expr::REPRESENTATION_VERSION.to_owned(),
        corpus_contract_version: CORPUS_CONTRACT_VERSION.to_owned(),
        snapshot_digest,
        compiler_identity: cfg.compiler_identity.clone(),
        exporter_identity: cfg.exporter_identity.clone(),
        declarations_seen: seen,
        declarations_inserted: inserted,
        declarations_duplicate: duplicates,
        transactions_committed,
        unique_dag_nodes_in_run: unique_nodes_inserted,
        total_expr_visits_in_run: total_expr_visits,
        deps_inserted,
        sigs_inserted,
        elapsed_us: started.elapsed().as_micros(),
    }))
}

fn resolve_expr_from_db(db: &SqliteDb, root_id: i64) -> Result<Value, EngineError> {
    let mut stack = std::collections::BTreeSet::new();
    resolve_expr_inner(db, root_id, &mut stack)
}

fn resolve_expr_inner(
    db: &SqliteDb,
    nid: i64,
    stack: &mut std::collections::BTreeSet<i64>,
) -> Result<Value, EngineError> {
    if !stack.insert(nid) {
        return Err(EngineError::new("dag-cycle", format!("cycle at expr_node id {nid}")));
    }
    let (node_key, tag, scalars_json, child_ids_json, child_keys_json, child_pos_json) = {
        let mut sel = db.prepare(
            "SELECT node_key,tag,scalars_json,child_ids_json,child_keys_json,child_pos_json FROM expr_node WHERE id=?",
        )?;
        sel.bind_i64(1, nid)?;
        if !sel.step()? {
            return Err(EngineError::new("missing-node", format!("expr_node id {nid} missing")));
        }
        (
            sel.col_text(0),
            sel.col_text(1),
            sel.col_text(2),
            sel.col_text(3),
            sel.col_text(4),
            sel.col_text(5),
        )
    };
    let scalars: Vec<String> = serde_json::from_str(&scalars_json)
        .map_err(|e| EngineError::new("corrupt-dag", format!("scalars_json at {nid}: {e}")))?;
    let child_ids: Vec<i64> = serde_json::from_str(&child_ids_json)
        .map_err(|e| EngineError::new("corrupt-dag", format!("child_ids_json at {nid}: {e}")))?;
    let child_keys: Vec<String> = serde_json::from_str(&child_keys_json)
        .map_err(|e| EngineError::new("corrupt-dag", format!("child_keys_json at {nid}: {e}")))?;
    let child_pos: Vec<usize> = serde_json::from_str(&child_pos_json)
        .map_err(|e| EngineError::new("corrupt-dag", format!("child_pos_json at {nid}: {e}")))?;

    if child_ids.len() != child_keys.len() || child_ids.len() != child_pos.len() {
        return Err(EngineError::new("corrupt-dag", format!("child array mismatch at {nid}")));
    }
    let recomputed = crate::expr::node_content_key(&tag, &scalars, &child_pos, &child_keys);
    if recomputed != node_key {
        return Err(EngineError::new(
            "node-key-collision",
            format!("expr_node {nid} stored key {node_key} != recomputed {recomputed}"),
        ));
    }
    let total_len = 1 + scalars.len() + child_ids.len();
    let mut out = Vec::with_capacity(total_len);
    out.push(Value::String(tag));
    let mut si = scalars.iter();
    let mut ci = child_ids.iter().zip(child_keys.iter());
    for i in 1..total_len {
        if child_pos.contains(&i) {
            let (&cid, expected_ck) = ci
                .next()
                .ok_or_else(|| EngineError::new("corrupt-dag", format!("missing child slot at {nid}")))?;
            let mut ck_sel = db.prepare("SELECT node_key FROM expr_node WHERE id=?")?;
            ck_sel.bind_i64(1, cid)?;
            if !ck_sel.step()? {
                return Err(EngineError::new("missing-node", format!("child expr_node {cid} missing")));
            }
            let actual_ck = ck_sel.col_text(0);
            if &actual_ck != expected_ck {
                return Err(EngineError::new(
                    "node-key-collision",
                    format!("child {cid} key {actual_ck} != parent expected {expected_ck}"),
                ));
            }
            out.push(resolve_expr_inner(db, cid, stack)?);
        } else {
            let raw = si
                .next()
                .ok_or_else(|| EngineError::new("corrupt-dag", format!("missing scalar slot at {nid}")))?;
            let val: Value = serde_json::from_str(raw)
                .map_err(|e| EngineError::new("corrupt-dag", format!("scalar JSON at {nid}: {e}")))?;
            out.push(val);
        }
    }
    stack.remove(&nid);
    Ok(Value::Array(out))
}

/// Exact bounded retrieval over active declarations with full provenance.
pub fn query_declarations(db_path: &Path, filter: &QueryFilter) -> EngineResult<Vec<DeclarationSummary>> {
    let db = SqliteDb::open(db_path)?;
    let mut clauses = vec!["d.stale=0", "d.superseded_by IS NULL"];
    let mut binds: Vec<String> = Vec::new();
    if let Some(ref v) = filter.name {
        clauses.push("d.name = ?");
        binds.push(v.clone());
    }
    if let Some(ref v) = filter.module {
        clauses.push("d.module = ?");
        binds.push(v.clone());
    }
    if let Some(ref v) = filter.contains {
        clauses.push("d.name LIKE ?");
        binds.push(format!("%{v}%"));
    }
    if let Some(ref v) = filter.exact_key {
        clauses.push("d.exact_key = ?");
        binds.push(v.clone());
    }
    if let Some(ref v) = filter.type_key {
        clauses.push("d.type_key = ?");
        binds.push(v.clone());
    }
    if let Some(ref v) = filter.kind {
        clauses.push("d.kind = ?");
        binds.push(v.clone());
    }
    let limit = filter.limit.clamp(1, 1000) as i64;
    let sql = format!(
        "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE {} ORDER BY d.id ASC LIMIT ?",
        clauses.join(" AND ")
    );
    let mut st = db.prepare(&sql)?;
    for (idx, val) in binds.iter().enumerate() {
        st.bind_text((idx + 1) as c_int, val)?;
    }
    st.bind_i64((binds.len() + 1) as c_int, limit)?;
    let mut out = Vec::new();
    while st.step()? {
        let (environment_sha256, artifact_sha256) = build_scope_parts(&st.col_text(14));
        out.push(DeclarationSummary {
            id: st.col_i64(0),
            module: st.col_text(1),
            name: st.col_text(2),
            kind: st.col_text(3),
            owner: st.col_text(4),
            universe_count: st.col_i64(5),
            exact_key: st.col_text(6),
            type_key: st.col_text(7),
            skeleton_key: st.col_text(8),
            head_constant: st.col_opt_text(9),
            checked_toolchain: st.col_text(10),
            package: st.col_text(11),
            source_sha256: st.col_text(12),
            module_build_id: st.col_opt_i64(13),
            environment_sha256,
            artifact_sha256,
        });
    }
    Ok(MathematicalOutcome::Accepted(out))
}

/// Inspect one declaration by ID or qualified name (optionally scoped by module),
/// verifying exact DAG round-trip reconstruction against stored content keys.
pub fn inspect_declaration(
    db_path: &Path,
    id: Option<i64>,
    name: Option<&str>,
    module: Option<&str>,
) -> EngineResult<DeclarationDetail> {
    let db = SqliteDb::open(db_path)?;
    let mut st = if let Some(target_id) = id {
        let mut s = db.prepare(
            "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),COALESCE(d.level_params_json,'[]'),d.type_root,d.body_root,COALESCE(d.record_json,'{}'),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE d.id=? LIMIT 1",
        )?;
        s.bind_i64(1, target_id)?;
        s
    } else if let Some(target_name) = name {
        if let Some(target_mod) = module {
            let mut s = db.prepare(
                "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),COALESCE(d.level_params_json,'[]'),d.type_root,d.body_root,COALESCE(d.record_json,'{}'),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.name=? AND d.module=? ORDER BY d.id ASC LIMIT 2",
            )?;
            s.bind_text(1, target_name)?;
            s.bind_text(2, target_mod)?;
            s
        } else {
            let mut s = db.prepare(
                "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),COALESCE(d.level_params_json,'[]'),d.type_root,d.body_root,COALESCE(d.record_json,'{}'),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.name=? ORDER BY d.id ASC LIMIT 2",
            )?;
            s.bind_text(1, target_name)?;
            s
        }
    } else {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "missing-selector".to_owned(),
            detail: "supply --id or --name to inspect".to_owned(),
        }));
    };

    if !st.step()? {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "not-found".to_owned(),
            detail: "no matching declaration found".to_owned(),
        }));
    }
    let (environment_sha256, artifact_sha256) = build_scope_parts(&st.col_text(18));
    let summary = DeclarationSummary {
        id: st.col_i64(0),
        module: st.col_text(1),
        name: st.col_text(2),
        kind: st.col_text(3),
        owner: st.col_text(4),
        universe_count: st.col_i64(5),
        exact_key: st.col_text(6),
        type_key: st.col_text(7),
        skeleton_key: st.col_text(8),
        head_constant: st.col_opt_text(9),
        checked_toolchain: st.col_text(10),
        package: st.col_text(11),
        source_sha256: st.col_text(12),
        module_build_id: st.col_opt_i64(17),
        environment_sha256,
        artifact_sha256,
    };
    let level_params: Vec<String> = serde_json::from_str(&st.col_text(13)).unwrap_or_default();
    let type_root = st.col_opt_i64(14);
    let body_root = st.col_opt_i64(15);
    let record_json = st.col_text(16);
    if id.is_none() && st.step()? {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "ambiguous-declaration".to_owned(),
            detail: "more than one active declaration matches; use query and inspect by ID".to_owned(),
        }));
    }
    drop(st);

    let type_tree = match type_root {
        Some(tid) => resolve_expr_from_db(&db, tid)?,
        None => Value::Null,
    };
    let body_tree = match body_root {
        Some(bid) => Some(resolve_expr_from_db(&db, bid)?),
        None => None,
    };
    let recomputed_exact = exact_key(summary.universe_count, &type_tree, body_tree.as_ref());
    let verified_round_trip = recomputed_exact == summary.exact_key;

    Ok(MathematicalOutcome::Accepted(DeclarationDetail {
        summary,
        level_params,
        type_tree,
        body_tree,
        record_json,
        verified_round_trip,
    }))
}

fn check_existing_schema(db: &SqliteDb) -> Result<(), RefusalOrError> {
    let mut st = db.prepare("PRAGMA user_version").map_err(RefusalOrError::Err)?;
    let ver = if st.step().map_err(RefusalOrError::Err)? {
        st.col_i64(0) as i32
    } else {
        0
    };
    if ver != SCHEMA_VERSION {
        return Err(RefusalOrError::Refused(RefusalReason {
            code: "incompatible-schema-version".to_owned(),
            detail: format!("expected PRAGMA user_version={SCHEMA_VERSION}, found {ver}"),
        }));
    }
    Ok(())
}

type DependencyPairs = BTreeSet<(String, String)>;

fn record_dep_pairs(row: &Value) -> Option<DependencyPairs> {
    let mut set = DependencyPairs::new();
    for (field, slot) in [("deps_type", "type"), ("deps_body", "body")] {
        let value = row.get(field)?;
        let names = value.as_array()?;
        if names.iter().any(|v| v.as_str().is_none_or(str::is_empty)) {
            return None;
        }
        for dep in extract_dep_names(Some(value)) {
            set.insert((slot.to_owned(), dep));
        }
    }
    Some(set)
}

fn recorded_dep_pairs(rec_json: &str) -> Option<DependencyPairs> {
    record_dep_pairs(&crate::expr::parse_json_bounded(rec_json, 2048).ok()?)
}

fn prepare_indexed_deps(db: &SqliteDb) -> Result<Stmt<'_>, EngineError> {
    db.prepare("SELECT slot, target_name FROM decl_dep WHERE decl_id=?")
}

fn indexed_dep_pairs(st: &mut Stmt<'_>, decl_id: i64) -> Result<DependencyPairs, EngineError> {
    st.reset()?;
    st.bind_i64(1, decl_id)?;
    let mut pairs = DependencyPairs::new();
    while st.step()? {
        pairs.insert((st.col_text(0), st.col_text(1)));
    }
    Ok(pairs)
}

fn reconcile_deps(
    db: &SqliteDb,
    ins: &mut Stmt<'_>,
    del: &mut Stmt<'_>,
    decl_id: i64,
    actual: &DependencyPairs,
    expected: &DependencyPairs,
) -> Result<usize, EngineError> {
    if actual == expected {
        return Ok(0);
    }
    let replace = actual.iter().any(|pair| !expected.contains(pair));
    if replace {
        del.reset()?;
        del.bind_i64(1, decl_id)?;
        let _ = del.step()?;
    }
    let mut inserted = 0;
    let empty = DependencyPairs::new();
    for (slot, name) in expected.difference(if replace { &empty } else { actual }) {
        ins.reset()?;
        ins.bind_i64(1, decl_id)?;
        ins.bind_text(2, name)?;
        ins.bind_text(3, slot)?;
        let _ = ins.step()?;
        inserted += db.changes().max(0) as usize;
    }
    Ok(inserted)
}

fn check_index_coverage(db: &SqliteDb) -> Result<(usize, usize, usize), RefusalOrError> {
    let table_count = {
        let mut st = db
            .prepare(
                "SELECT COUNT(*) FROM sqlite_master WHERE type='table' AND name IN ('decl_structural_sig','decl_dep')",
            )
            .map_err(RefusalOrError::Err)?;
        if st.step().map_err(RefusalOrError::Err)? {
            st.col_i64(0).max(0) as usize
        } else {
            0
        }
    };
    if table_count < 2 {
        return Err(RefusalOrError::Refused(RefusalReason {
            code: "incomplete-index-coverage".to_owned(),
            detail: "historical schema-v4 database is missing decl_structural_sig and/or decl_dep tables; run `aleph-ir backfill` first".to_owned(),
        }));
    }
    let total_active = {
        let mut st = db
            .prepare("SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL")
            .map_err(RefusalOrError::Err)?;
        if st.step().map_err(RefusalOrError::Err)? {
            st.col_i64(0).max(0) as usize
        } else {
            0
        }
    };
    let indexed_sig = {
        let mut st = db
            .prepare(
                "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL",
            )
            .map_err(RefusalOrError::Err)?;
        if st.step().map_err(RefusalOrError::Err)? {
            st.col_i64(0).max(0) as usize
        } else {
            0
        }
    };
    let missing_sig = total_active.saturating_sub(indexed_sig);

    let mut indexed_deps = prepare_indexed_deps(db).map_err(RefusalOrError::Err)?;
    let mut dep_mismatch_decls = 0usize;
    {
        let mut st = db
            .prepare(
                "SELECT d.id, d.record_json FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL",
            )
            .map_err(RefusalOrError::Err)?;
        while st.step().map_err(RefusalOrError::Err)? {
            let decl_id = st.col_i64(0);
            let rec_json = st.col_text(1);
            match recorded_dep_pairs(&rec_json) {
                None => {
                    dep_mismatch_decls += 1;
                }
                Some(expected) => {
                    let actual = indexed_dep_pairs(&mut indexed_deps, decl_id)
                        .map_err(RefusalOrError::Err)?;
                    if actual != expected {
                        dep_mismatch_decls += 1;
                    }
                }
            }
        }
    }

    if missing_sig > 0 || dep_mismatch_decls > 0 {
        return Err(RefusalOrError::Refused(RefusalReason {
            code: "incomplete-index-coverage".to_owned(),
            detail: format!(
                "{missing_sig} missing signatures and {dep_mismatch_decls} missing or mismatched dependency sets across {total_active} active declarations; run `aleph-ir backfill` first"
            ),
        }));
    }
    Ok((total_active, indexed_sig, missing_sig))
}

const DEP_NODE_COLUMNS: &str =
    "d.id,d.module,d.name,COALESCE(m.package,''),COALESCE(m.checked_toolchain,''),COALESCE(m.import_closure_digest,'')";

// The environment prefix excludes the artifact digest so modules from the
// same explicitly supplied build environment can resolve one another.
const DEP_ENV_COLUMNS: &str = "CASE WHEN m.import_closure_digest LIKE 'build/v1:%' THEN SUBSTR(m.import_closure_digest,10,64) ELSE '' END";
const DEP_ENV_FILTER: &str = "COALESCE(m.checked_toolchain,'')=? AND (CASE WHEN m.import_closure_digest LIKE 'build/v1:%' THEN SUBSTR(m.import_closure_digest,10,64) ELSE '' END)=? AND (?!='' OR COALESCE(m.package,'')=?)";

fn external_node_info(name: &str, origin: Option<&DepNodeInfo>, ambiguous: bool) -> DepNodeInfo {
    let environment = origin.and_then(|node| node.environment_sha256.clone());
    let status = if ambiguous { "ambiguous" } else { "external_or_missing" };
    let prefix = if ambiguous { "ambiguous" } else { "external" };
    let node_id = match (&environment, origin) {
        (Some(env), Some(node)) => format!("{prefix}:{env}@{}::{name}", node.checked_toolchain.as_deref().unwrap_or("")),
        _ => format!("{prefix}:{name}"),
    };
    DepNodeInfo {
        node_id,
        name: name.to_owned(),
        status: status.to_owned(),
        decl_id: None,
        module: None,
        package: origin.and_then(|node| node.package.clone()),
        checked_toolchain: origin.and_then(|node| node.checked_toolchain.clone()),
        environment_sha256: environment,
        artifact_sha256: None,
    }
}

fn read_dep_node(st: &Stmt<'_>, status: &str) -> DepNodeInfo {
    let decl_id = st.col_i64(0);
    let module = st.col_text(1);
    let name = st.col_text(2);
    let package = st.col_text(3);
    let toolchain = st.col_text(4);
    let scope = st.col_text(5);
    let (environment, artifact) = build_scope_parts(&scope);
    let prefix = if status == "stale" { "stale" } else { "decl" };
    DepNodeInfo {
        node_id: format!("{prefix}:{package}@{toolchain}::{module}::{name}#{decl_id}"),
        name,
        status: status.to_owned(),
        decl_id: Some(decl_id),
        module: Some(module),
        package: Some(package),
        checked_toolchain: Some(toolchain),
        environment_sha256: environment,
        artifact_sha256: artifact,
    }
}

fn bind_dep_domain(st: &mut Stmt<'_>, name: &str, node: &DepNodeInfo) -> Result<(), EngineError> {
    let environment = node.environment_sha256.as_deref().unwrap_or("");
    st.reset()?;
    st.bind_text(1, name)?;
    st.bind_text(2, node.checked_toolchain.as_deref().unwrap_or(""))?;
    st.bind_text(3, environment)?;
    st.bind_text(4, environment)?;
    st.bind_text(5, node.package.as_deref().unwrap_or(""))?;
    Ok(())
}

fn collect_clusters(
    db: &SqliteDb,
    sql: &str,
    sample_sql: &str,
    min_cluster: usize,
    limit: usize,
    classification: &str,
) -> Result<Vec<FamilyCluster>, EngineError> {
    let mut out = Vec::new();
    let mut st = db.prepare(sql)?;
    st.bind_i64(1, min_cluster.max(1) as i64)?;
    st.bind_i64(2, limit.clamp(1, 500) as i64)?;
    let mut rows: Vec<(String, usize, usize)> = Vec::new();
    while st.step()? {
        rows.push((
            st.col_text(0),
            st.col_i64(1).max(0) as usize,
            st.col_i64(2).max(0) as usize,
        ));
    }
    drop(st);
    let mut s_stmt = db.prepare(sample_sql)?;
    for (key, count, distinct_modules) in rows {
        s_stmt.reset()?;
        s_stmt.bind_text(1, &key)?;
        let mut samples = Vec::new();
        let mut sample_decl_ids = Vec::new();
        while s_stmt.step()? {
            samples.push(s_stmt.col_text(0));
            sample_decl_ids.push(s_stmt.col_i64(1));
        }
        out.push(FamilyCluster {
            key,
            count,
            distinct_modules,
            sample_names: samples,
            sample_decl_ids,
            classification: classification.to_owned(),
        });
    }
    Ok(out)
}

/// Analyze structural clusters, `pi`-peeled head coverage, coercion depth, and dependency hubs.
pub fn analyze_families(
    db_path: &Path,
    min_cluster: usize,
    limit: usize,
) -> EngineResult<FamilyAnalysisReport> {
    let db = SqliteDb::open(db_path)?;
    if let Err(stop) = check_existing_schema(&db) {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }
    let _snapshot = db.begin_read()?;
    let (total_active_decls, indexed_sig_decls, missing_sig_decls) =
        match check_index_coverage(&db) {
            Ok(v) => v,
            Err(RefusalOrError::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
            Err(RefusalOrError::Err(e)) => return Err(e),
        };

    let scalar_count = |sql: &str| -> Result<usize, EngineError> {
        let mut st = db.prepare(sql)?;
        if st.step()? {
            Ok(st.col_i64(0).max(0) as usize)
        } else {
            Ok(0)
        }
    };
    let thm_def_count = scalar_count(
        "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND kind IN ('theorem','def')",
    )?;
    let old_head_constant_non_null = scalar_count(
        "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND kind IN ('theorem','def') AND head_constant IS NOT NULL AND head_constant != ''",
    )?;
    let conclusion_head_non_null = scalar_count(
        "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') AND s.conclusion_head IS NOT NULL AND s.conclusion_head != ''",
    )?;
    let with_body_count = scalar_count(
        "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND body_root IS NOT NULL",
    )?;
    let thm_with_body_count = scalar_count(
        "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND kind='theorem' AND body_root IS NOT NULL",
    )?;
    let total_dep_edges = scalar_count(
        "SELECT COUNT(*) FROM decl_dep dd JOIN declaration d ON d.id=dd.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL",
    )?;
    let max_coercion_depth = scalar_count(
        "SELECT COALESCE(MAX(s.coercion_depth),0) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL",
    )?;

    let mut basis_hint_counts = std::collections::BTreeMap::new();
    {
        let mut st = db.prepare(
            "SELECT s.basis_hint, COUNT(*) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL GROUP BY s.basis_hint",
        )?;
        while st.step()? {
            basis_hint_counts.insert(st.col_text(0), st.col_i64(1).max(0) as usize);
        }
    }

    let mut coercion_depth_histogram = std::collections::BTreeMap::new();
    {
        let mut st = db.prepare(
            "SELECT s.coercion_depth, COUNT(*) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL GROUP BY s.coercion_depth ORDER BY s.coercion_depth ASC",
        )?;
        while st.step()? {
            coercion_depth_histogram
                .insert(st.col_i64(0).to_string(), st.col_i64(1).max(0) as usize);
        }
    }

    let exact_expression_clusters = collect_clusters(
        &db,
        "SELECT d.exact_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.body_root IS NOT NULL GROUP BY d.exact_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, d.exact_key LIMIT ?",
        "SELECT d.name,d.id FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.body_root IS NOT NULL AND d.exact_key=? ORDER BY d.name,d.id LIMIT 5",
        min_cluster,
        limit,
        "exact-type-and-body-key-lead",
    )?;

    let shared_body_clusters = collect_clusters(
        &db,
        "SELECT n.node_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d JOIN expr_node n ON n.id=d.body_root WHERE d.stale=0 AND d.superseded_by IS NULL GROUP BY n.node_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, n.node_key LIMIT ?",
        "SELECT d.name,d.id FROM declaration d JOIN expr_node n ON n.id=d.body_root WHERE d.stale=0 AND d.superseded_by IS NULL AND n.node_key=? ORDER BY d.name,d.id LIMIT 5",
        min_cluster,
        limit,
        "shared-body-dag-root-lead",
    )?;

    let exact_type_clusters = collect_clusters(
        &db,
        "SELECT d.type_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') GROUP BY d.type_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, d.type_key ASC LIMIT ?",
        "SELECT d.name,d.id FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') AND d.type_key=? ORDER BY d.name,d.id LIMIT 5",
        min_cluster,
        limit,
        "exact-type-key-lead",
    )?;

    let stripped_type_clusters = collect_clusters(
        &db,
        "SELECT s.stripped_type_key, COUNT(*), COUNT(DISTINCT d.module) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') GROUP BY s.stripped_type_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, s.stripped_type_key ASC LIMIT ?",
        "SELECT d.name,d.id FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') AND s.stripped_type_key=? ORDER BY d.name,d.id LIMIT 5",
        min_cluster,
        limit,
        "stripped-type-lead",
    )?;

    let coercion_stripped_clusters = collect_clusters(
        &db,
        "SELECT s.coercion_stripped_key, COUNT(*), COUNT(DISTINCT d.module) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') GROUP BY s.coercion_stripped_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, s.coercion_stripped_key ASC LIMIT ?",
        "SELECT d.name,d.id FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') AND s.coercion_stripped_key=? ORDER BY d.name,d.id LIMIT 5",
        min_cluster,
        limit,
        "structural-lead-only-not-equivalence",
    )?;

    let mut top_dep_hubs = Vec::new();
    {
        let mut st = db.prepare(
            "SELECT dd.target_name, COUNT(*) FROM decl_dep dd JOIN declaration d ON d.id=dd.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL GROUP BY dd.target_name ORDER BY COUNT(*) DESC, dd.target_name ASC LIMIT ?",
        )?;
        st.bind_i64(1, limit.clamp(1, 500) as i64)?;
        while st.step()? {
            top_dep_hubs.push(DepHub {
                target_name: st.col_text(0),
                incoming_edges: st.col_i64(1).max(0) as usize,
            });
        }
    }

    Ok(MathematicalOutcome::Accepted(FamilyAnalysisReport {
        db_path: db_path.to_string_lossy().into_owned(),
        total_active_decls,
        indexed_sig_decls,
        missing_sig_decls,
        index_coverage_complete: missing_sig_decls == 0,
        thm_def_count,
        old_head_constant_non_null,
        conclusion_head_non_null,
        with_body_count,
        thm_with_body_count,
        total_dep_edges,
        max_coercion_depth,
        basis_hint_counts,
        coercion_depth_histogram,
        exact_expression_clusters,
        shared_body_clusters,
        exact_type_clusters,
        stripped_type_clusters,
        coercion_stripped_clusters,
        top_dep_hubs,
    }))
}

/// Bounded forward or reverse dependency traversal over `decl_dep`.
pub fn query_deps(
    db_path: &Path,
    name: &str,
    direction: &str,
    max_depth: usize,
    max_nodes: usize,
) -> EngineResult<DepQueryReport> {
    query_deps_scoped(db_path, name, direction, max_depth, max_nodes, None, None, None)
}

/// Bounded environment-qualified forward or reverse dependency traversal over `decl_dep`.
///
/// A unique match is a name lookup within the claimed scope. These edges do not
/// certify compiler bindings. Unscoped historical data retains package/toolchain lookup.
#[allow(clippy::too_many_arguments)]
pub fn query_deps_scoped(
    db_path: &Path,
    name: &str,
    direction: &str,
    max_depth: usize,
    max_nodes: usize,
    package: Option<&str>,
    toolchain: Option<&str>,
    decl_id: Option<i64>,
) -> EngineResult<DepQueryReport> {
    if direction != "forward" && direction != "reverse" {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "invalid-direction".to_owned(),
            detail: format!("direction must be 'forward' or 'reverse', got '{direction}'"),
        }));
    }
    let db = SqliteDb::open(db_path)?;
    if let Err(stop) = check_existing_schema(&db) {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }
    let _snapshot = db.begin_read()?;
    let (total_active_decls, indexed_sig_decls, missing_sig_decls) =
        match check_index_coverage(&db) {
            Ok(v) => v,
            Err(RefusalOrError::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
            Err(RefusalOrError::Err(e)) => return Err(e),
        };

    let bound_nodes = max_nodes.clamp(1, 50_000);
    let mut visited: std::collections::BTreeMap<String, DepNodeInfo> =
        std::collections::BTreeMap::new();
    let mut frontier: std::collections::VecDeque<(DepNodeInfo, usize)> =
        std::collections::VecDeque::new();
    let mut edges: Vec<DepEdge> = Vec::new();
    let mut truncated = false;
    let mut boundary_edges_omitted: usize = 0;

    let active = "d.stale=0 AND d.superseded_by IS NULL";
    let stale = "(d.stale!=0 OR d.superseded_by IS NOT NULL)";
    let declarations = "declaration d LEFT JOIN module_build m ON m.id=d.module_build_id";
    let mut roots = Vec::new();
    if let Some(target_id) = decl_id {
        let mut st = db.prepare(&format!(
            "SELECT {DEP_NODE_COLUMNS}, {stale} FROM {declarations} WHERE d.id=?"
        ))?;
        st.bind_i64(1, target_id)?;
        if !st.step()? {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "not-found".to_owned(),
                detail: format!("declaration id {target_id} not found"),
            }));
        }
        roots.push(read_dep_node(&st, if st.col_i64(6) != 0 { "stale" } else { "resolved" }));
    } else {
        let mut filters = vec!["d.name=?"];
        let mut binds = vec![name];
        if let Some(pkg) = package {
            filters.push("COALESCE(m.package,'')=?");
            binds.push(pkg);
        }
        if let Some(tc) = toolchain {
            filters.push("COALESCE(m.checked_toolchain,'')=?");
            binds.push(tc);
        }
        for (predicate, status) in [(active, "resolved"), (stale, "stale")] {
            let mut st = db.prepare(&format!(
                "SELECT {DEP_NODE_COLUMNS} FROM {declarations} WHERE {predicate} AND {} ORDER BY d.id LIMIT {}",
                filters.join(" AND "), bound_nodes + 1,
            ))?;
            for (idx, val) in binds.iter().enumerate() {
                st.bind_text((idx + 1) as c_int, val)?;
            }
            while st.step()? {
                roots.push(read_dep_node(&st, status));
            }
            if !roots.is_empty() {
                break;
            }
        }
        if roots.is_empty() {
            roots.push(external_node_info(name, None, false));
        }
    }
    for root in roots {
        if visited.len() >= bound_nodes {
            truncated = true;
            break;
        }
        visited.insert(root.node_id.clone(), root.clone());
        frontier.push_back((root, 0));
    }

    let mut fwd = db.prepare("SELECT target_name,slot FROM decl_dep WHERE decl_id=? ORDER BY target_name,slot")?;
    let resolve = |status| db.prepare(&format!(
        "SELECT {DEP_NODE_COLUMNS} FROM {declarations}
         WHERE {status} AND d.name=? AND {DEP_ENV_FILTER} ORDER BY d.id LIMIT 2",
    ));
    let mut active_match = resolve(active)?;
    let mut stale_match = resolve(stale)?;
    let callers = "decl_dep dd JOIN declaration d ON d.id=dd.decl_id LEFT JOIN module_build m ON m.id=d.module_build_id";
    let mut scoped_reverse = db.prepare(&format!(
        "SELECT {DEP_NODE_COLUMNS},dd.slot FROM {callers}
         WHERE {active} AND dd.target_name=? AND {DEP_ENV_FILTER} ORDER BY d.id,dd.slot",
    ))?;
    let mut external_reverse = db.prepare(&format!(
        "SELECT {DEP_NODE_COLUMNS},dd.slot FROM {callers}
         WHERE {active} AND dd.target_name=? AND ({DEP_ENV_COLUMNS})=''
         AND (? IS NULL OR m.package=?) AND (? IS NULL OR m.checked_toolchain=?) ORDER BY d.id,dd.slot",
    ))?;
    let mut ambiguous_reverse_lookups = 0;
    #[allow(clippy::too_many_arguments)]
    fn admit_edge(
        direction: &str,
        bound_nodes: usize,
        visited: &mut std::collections::BTreeMap<String, DepNodeInfo>,
        frontier: &mut std::collections::VecDeque<(DepNodeInfo, usize)>,
        edges: &mut Vec<DepEdge>,
        truncated: &mut bool,
        boundary_edges_omitted: &mut usize,
        cur: &DepNodeInfo,
        neighbor: DepNodeInfo,
        slot: String,
        depth: usize,
    ) {
        if !visited.contains_key(&neighbor.node_id) {
            if visited.len() >= bound_nodes {
                *truncated = true;
                *boundary_edges_omitted += 1;
                return;
            }
            visited.insert(neighbor.node_id.clone(), neighbor.clone());
            frontier.push_back((neighbor.clone(), depth + 1));
        }
        let (from_name, to_name) = if direction == "forward" {
            (cur.node_id.clone(), neighbor.node_id)
        } else {
            (neighbor.node_id, cur.node_id.clone())
        };
        let binding = if direction == "forward" {
            visited[&to_name].status.as_str()
        } else {
            cur.status.as_str()
        };
        let binding = match binding {
            "resolved" => "unverified_name_match",
            "stale" => "stale_candidate",
            "ambiguous" => "ambiguous",
            _ => "unresolved",
        };
        edges.push(DepEdge { from_name, to_name, slot, binding: binding.to_owned() });
    }

    while let Some((cur, depth)) = frontier.pop_front() {
        if depth >= max_depth {
            continue;
        }
        let mut connect = |neighbor, slot| {
            admit_edge(direction, bound_nodes, &mut visited, &mut frontier, &mut edges,
                &mut truncated, &mut boundary_edges_omitted, &cur, neighbor, slot, depth);
        };
        if direction == "forward" {
            let Some(id) = cur.decl_id else { continue };
            fwd.reset()?;
            fwd.bind_i64(1, id)?;
            while fwd.step()? {
                let target = fwd.col_text(0);
                let mut neighbor = None;
                for (stmt, status) in [(&mut active_match, "resolved"), (&mut stale_match, "stale")] {
                    bind_dep_domain(stmt, &target, &cur)?;
                    if stmt.step()? {
                        let found = read_dep_node(stmt, status);
                        neighbor = Some(if stmt.step()? {
                            external_node_info(&target, Some(&cur), true)
                        } else {
                            found
                        });
                        break;
                    }
                }
                connect(neighbor.unwrap_or_else(|| external_node_info(&target, Some(&cur), false)), fwd.col_text(1));
            }
        } else if cur.status == "resolved" {
            bind_dep_domain(&mut active_match, &cur.name, &cur)?;
            if active_match.step()? && active_match.step()? {
                ambiguous_reverse_lookups += 1;
                continue;
            }
            bind_dep_domain(&mut scoped_reverse, &cur.name, &cur)?;
            while scoped_reverse.step()? {
                connect(read_dep_node(&scoped_reverse, "resolved"), scoped_reverse.col_text(6));
            }
        } else if cur.status == "external_or_missing" && cur.environment_sha256.is_none() {
            external_reverse.reset()?;
            external_reverse.bind_text(1, &cur.name)?;
            external_reverse.bind_opt_text(2, package)?;
            external_reverse.bind_opt_text(3, package)?;
            external_reverse.bind_opt_text(4, toolchain)?;
            external_reverse.bind_opt_text(5, toolchain)?;
            while external_reverse.step()? {
                connect(read_dep_node(&external_reverse, "resolved"), external_reverse.col_text(6));
            }
        }
    }

    let mut nodes: Vec<String> = Vec::with_capacity(visited.len());
    let mut node_details: Vec<DepNodeInfo> = Vec::with_capacity(visited.len());
    let mut node_statuses: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();
    let mut status_counts: std::collections::BTreeMap<String, usize> =
        std::collections::BTreeMap::new();
    for (nid, info) in visited {
        nodes.push(nid.clone());
        node_statuses.insert(nid, info.status.clone());
        *status_counts.entry(info.status.clone()).or_insert(0) += 1;
        node_details.push(info);
    }

    Ok(MathematicalOutcome::Accepted(DepQueryReport {
        db_path: db_path.to_string_lossy().into_owned(),
        root: name.to_owned(),
        direction: direction.to_owned(),
        max_depth,
        indexed_sig_decls,
        total_active_decls,
        index_coverage_complete: missing_sig_decls == 0,
        boundary_edges_omitted,
        ambiguous_reverse_lookups,
        nodes,
        node_details,
        node_statuses,
        status_counts,
        edges,
        truncated,
    }))
}

/// Idempotently ensure additive `decl_dep` and `decl_structural_sig` tables exist on a
/// `user_version = 4` database and backfill both missing signatures and missing/mismatched
/// dependency sets for active declarations (even when a signature row already exists).
pub fn backfill_deps_and_sigs(db_path: &Path) -> EngineResult<BackfillReport> {
    let db = SqliteDb::open(db_path)?;
    if let Err(stop) = db.init_schema() {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }
    let mut scan = db.prepare(
        "SELECT d.id,s.decl_id IS NULL FROM declaration d LEFT JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.id>? ORDER BY d.id LIMIT 128",
    )?;
    let mut indexed_deps = prepare_indexed_deps(&db)?;
    let mut ins_sig = db.prepare(
        "INSERT OR IGNORE INTO decl_structural_sig(decl_id,conclusion_head,pi_depth,coercion_depth,stripped_type_key,coercion_stripped_key,basis_hint) VALUES(?,?,?,?,?,?,?)",
    )?;
    let mut del_dep = db.prepare("DELETE FROM decl_dep WHERE decl_id=?")?;
    let mut ins_dep = db.prepare(
        "INSERT OR IGNORE INTO decl_dep(decl_id,target_name,slot) VALUES(?,?,?)",
    )?;
    let mut declarations_scanned = 0;
    let mut sigs_inserted = 0;
    let mut deps_inserted = 0;
    let mut cursor = 0;
    loop {
        let tx = db.begin_immediate()?;
        scan.reset()?;
        scan.bind_i64(1, cursor)?;
        // Materialize only IDs here. Updating a table joined by an active cursor can
        // otherwise change its remaining rows.
        let mut batch = Vec::new();
        while scan.step()? {
            batch.push((scan.col_i64(0), scan.col_i64(1) != 0));
        }
        if batch.is_empty() {
            break;
        }
        let mut record = db.prepare("SELECT record_json FROM declaration WHERE id=?")?;
        for (decl_id, needs_sig) in batch {
            cursor = decl_id;
            record.reset()?;
            record.bind_i64(1, decl_id)?;
            if !record.step()? {
                continue;
            }
            let Ok(row) = crate::expr::parse_json_bounded(&record.col_text(0), 2048) else {
                continue;
            };
            let expected = record_dep_pairs(&row);
            let actual = indexed_dep_pairs(&mut indexed_deps, decl_id)?;
            if needs_sig || expected.as_ref().is_some_and(|deps| deps != &actual) {
                declarations_scanned += 1;
            }
            if let Some(type_tree) = row.get("type_tree").filter(|_| needs_sig) {
                let sig = compute_structural_sig(type_tree);
                ins_sig.reset()?;
                ins_sig.bind_i64(1, decl_id)?;
                ins_sig.bind_opt_text(2, sig.conclusion_head.as_deref())?;
                ins_sig.bind_i64(3, sig.pi_depth as i64)?;
                ins_sig.bind_i64(4, sig.coercion_depth as i64)?;
                ins_sig.bind_text(5, &sig.stripped_type_key)?;
                ins_sig.bind_text(6, &sig.coercion_stripped_key)?;
                ins_sig.bind_text(7, &sig.basis_hint)?;
                let _ = ins_sig.step()?;
                sigs_inserted += db.changes().max(0) as usize;
            }
            if let Some(deps) = expected {
                deps_inserted += reconcile_deps(&db, &mut ins_dep, &mut del_dep, decl_id, &actual, &deps)?;
            }
        }
        tx.commit()?;
    }
    let _snapshot = db.begin_read()?;
    let total_active_decls = {
        let mut st = db.prepare("SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL")?;
        if st.step()? { st.col_i64(0).max(0) as usize } else { 0 }
    };
    let indexed_sig_decls = {
        let mut st = db.prepare(
            "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL",
        )?;
        if st.step()? { st.col_i64(0).max(0) as usize } else { 0 }
    };
    let missing_sig_decls = total_active_decls.saturating_sub(indexed_sig_decls);
    let index_coverage_complete = match check_index_coverage(&db) {
        Ok(_) => true,
        Err(RefusalOrError::Refused(_)) => false,
        Err(RefusalOrError::Err(e)) => return Err(e),
    };
    Ok(MathematicalOutcome::Accepted(BackfillReport {
        db_path: db_path.to_string_lossy().into_owned(),
        schema_version: SCHEMA_VERSION,
        declarations_scanned,
        sigs_inserted,
        deps_inserted,
        total_active_decls,
        indexed_sig_decls,
        missing_sig_decls,
        index_coverage_complete,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn ingest_query_inspect_and_restart_idempotence() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_store_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("corpus.sqlite");

        let corpus = concat!(
            r#"{"module":"Aleph.A","name":"Aleph.A.id","kind":"def","level_params":["u"],"type_tree":["pi",0,["sort",["u",0]],["v",0]],"body_tree":["lam",0,["sort",["u",0]],["v",0]]}"#,
            "\n",
            r#"{"module":"Aleph.B","name":"Aleph.B.const","kind":"theorem","level_params":[],"type_tree":["c",[null,"True"],[]],"body_tree":null}"#,
            "\n",
            r#"{"module":"Aleph.B","name":"Aleph.B.pair","kind":"def","level_params":[],"type_tree":["c",[null,"Nat"],[]],"body_tree":["nat",42]}"#,
            "\n"
        );

        // Interrupted run: stop after 1 declaration
        let interrupted = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "Lean 4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "aleph".to_owned(),
                source_sha256: "abc".to_owned(),
                owner: String::new(),
                batch_size: 1,
                resume: true,
                budget: Budget {
                    max_decls: Some(1),
                    ..Budget::unbounded()
                },
            },
        )
        .expect("no engine error");
        assert!(matches!(
            interrupted,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                declarations_processed: 1,
                ..
            })
        ));

        // Restart run: completes remaining 2 declarations without duplicating first
        let resumed = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "Lean 4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "aleph".to_owned(),
                source_sha256: "abc".to_owned(),
                owner: String::new(),
                batch_size: 2,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("no engine error");
        match resumed {
            MathematicalOutcome::Accepted(r) => {
                assert_eq!(r.declarations_seen, 3);
                assert_eq!(r.declarations_inserted, 2);
                assert_eq!(r.declarations_duplicate, 1);
            }
            other => panic!("expected accepted, got {other:?}"),
        }

        // Exact query by module, fragment, kind
        let q = query_declarations(
            &db_path,
            &QueryFilter {
                name: None,
                module: Some("Aleph.B".to_owned()),
                contains: Some("pair".to_owned()),
                exact_key: None,
                type_key: None,
                kind: Some("def".to_owned()),
                limit: 10,
            },
        )
        .expect("no engine error");
        let hits = match q {
            MathematicalOutcome::Accepted(h) => h,
            other => panic!("expected hits, got {other:?}"),
        };
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].name, "Aleph.B.pair");

        // Inspect verifies DAG round-trip reconstruction
        let detail = inspect_declaration(&db_path, None, Some("Aleph.A.id"), Some("Aleph.A"))
            .expect("no engine error");
        match detail {
            MathematicalOutcome::Accepted(d) => {
                assert!(d.verified_round_trip);
                assert_eq!(d.summary.module, "Aleph.A");
                assert!(d.body_tree.is_some());
            }
            other => panic!("expected detail, got {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn incompatible_schema_version_is_refused() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_bad_schema_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("old.sqlite");
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec("CREATE TABLE declaration(id INTEGER PRIMARY KEY); PRAGMA user_version=2;")
                .unwrap();
        }
        let line = r#"{"module":"M","name":"x","kind":"def","type_tree":["sort",["0"]],"body_tree":null}"#;
        let out = ingest_jsonl(
            Cursor::new(line),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "Lean 4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "p".to_owned(),
                source_sha256: "s".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: false,
                budget: Budget::unbounded(),
            },
        )
        .expect("refusal, not engine error");
        assert!(matches!(
            out,
            MathematicalOutcome::Refused(r) if r.code == "incompatible-schema-version"
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn decl_dep_structural_sig_analyze_families_and_query_deps() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_families_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("fam.sqlite");

        let corpus = concat!(
            r#"{"module":"M.Mul","name":"M.Mul.op_eq","kind":"theorem","level_params":["u"],"type_tree":["pi",1,["sort",["s",["u",0]]],["pi",3,["@",["c",[null,"Group"],[["u",0]]],["v",0]],["pi",0,["v",1],["pi",0,["v",2],["@",["@",["@",["c",[null,"Eq"],[["s",["u",0]]]],["v",3]],["@",["@",["c",[[null,"HMul"],"hMul"],[]],["v",1]],["v",0]]],["v",1]]]]]],"body_tree":null,"deps_type":["Eq","Group","HMul.hMul"],"deps_body":[]}"#,
            "\n",
            r#"{"module":"M.Add","name":"M.Add.op_eq","kind":"theorem","level_params":["u"],"type_tree":["pi",1,["sort",["s",["u",0]]],["pi",3,["@",["c",[null,"AddGroup"],[["u",0]]],["v",0]],["pi",0,["v",1],["pi",0,["v",2],["@",["@",["@",["c",[null,"Eq"],[["s",["u",0]]]],["v",3]],["@",["@",["c",[[null,"HAdd"],"hAdd"],[]],["v",1]],["v",0]]],["v",1]]]]]],"body_tree":null,"deps_type":["Eq","AddGroup","HAdd.hAdd"],"deps_body":[]}"#,
            "\n",
            r#"{"module":"M.Use","name":"M.Use.caller","kind":"def","level_params":[],"type_tree":["c",[null,"Nat"],[]],"body_tree":["c",[[null,"M"],"Mul"],"op_eq"],"deps_type":["Nat"],"deps_body":["M.Mul.op_eq"]}"#,
            "\n"
        );

        let res = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "Lean 4.36.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "mathlib".to_owned(),
                source_sha256: "xyz".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("no engine error");
        match res {
            MathematicalOutcome::Accepted(r) => {
                assert_eq!(r.declarations_inserted, 3);
                assert_eq!(r.sigs_inserted, 3);
                assert_eq!(r.deps_inserted, 8);
            }
            other => panic!("expected accepted, got {other:?}"),
        }

        let fam = analyze_families(&db_path, 2, 10).expect("no engine error");
        match fam {
            MathematicalOutcome::Accepted(f) => {
                assert_eq!(f.total_active_decls, 3);
                assert_eq!(f.old_head_constant_non_null, 1);
                assert_eq!(f.conclusion_head_non_null, 3);
                assert_eq!(f.total_dep_edges, 8);
                assert_eq!(f.exact_type_clusters.len(), 0);
                assert_eq!(f.coercion_stripped_clusters.len(), 1);
                assert_eq!(f.coercion_stripped_clusters[0].count, 2);
                assert_eq!(
                    f.coercion_stripped_clusters[0].classification,
                    "structural-lead-only-not-equivalence"
                );
            }
            other => panic!("expected accepted family analysis, got {other:?}"),
        }

        let fwd = query_deps(&db_path, "M.Use.caller", "forward", 2, 10).expect("no engine error");
        match fwd {
            MathematicalOutcome::Accepted(d) => {
                assert!(!d.truncated);
                assert!(d.index_coverage_complete);
                assert!(d.node_details.iter().any(|n| n.name == "M.Mul.op_eq" && n.status == "resolved"));
                assert!(d.node_details.iter().any(|n| n.name == "Eq" && n.status == "external_or_missing"));
                let node_set: std::collections::BTreeSet<&str> =
                    d.nodes.iter().map(String::as_str).collect();
                for e in &d.edges {
                    assert!(node_set.contains(e.from_name.as_str()));
                    assert!(node_set.contains(e.to_name.as_str()));
                }
            }
            other => panic!("expected forward deps, got {other:?}"),
        }

        let rev = query_deps(&db_path, "Eq", "reverse", 2, 2).expect("no engine error");
        match rev {
            MathematicalOutcome::Accepted(d) => {
                assert!(d.truncated);
                assert!(d.nodes.len() <= 2);
                let node_set: std::collections::BTreeSet<&str> =
                    d.nodes.iter().map(String::as_str).collect();
                for e in &d.edges {
                    assert!(node_set.contains(e.from_name.as_str()));
                    assert!(node_set.contains(e.to_name.as_str()));
                }
            }
            other => panic!("expected reverse deps, got {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn legacy_v4_db_migration_and_backfill_is_idempotent() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_backfill_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("legacy_v4.sqlite");
        let rec = r#"{"module":"M","name":"M.thm","kind":"theorem","level_params":[],"type_tree":["pi",0,["sort",["0"]],["c",[null,"Eq"],[]]],"body_tree":null,"deps_type":["Eq","MissingExt"],"deps_body":[]}"#;
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec(SCHEMA_SQL).unwrap();
            db.exec("DROP TABLE decl_dep; DROP TABLE decl_structural_sig; PRAGMA user_version=4;")
                .unwrap();
            let mut ins = db.prepare(
                "INSERT INTO declaration(module,name,kind,owner,universe_count,exact_key,type_key,skeleton_key,record_json,stale) VALUES('M','M.thm','theorem','',0,'e','t','s',?,0)",
            ).unwrap();
            ins.bind_text(1, rec).unwrap();
            let _ = ins.step().unwrap();
        }

        let first = backfill_deps_and_sigs(&db_path).expect("no engine error");
        match first {
            MathematicalOutcome::Accepted(r) => {
                assert_eq!(r.schema_version, 4);
                assert_eq!(r.declarations_scanned, 1);
                assert_eq!(r.sigs_inserted, 1);
                assert_eq!(r.deps_inserted, 2);
                assert_eq!(r.total_active_decls, 1);
                assert_eq!(r.indexed_sig_decls, 1);
                assert_eq!(r.missing_sig_decls, 0);
                assert!(r.index_coverage_complete);
            }
            other => panic!("expected accepted backfill, got {other:?}"),
        }

        // Second backfill is strictly idempotent.
        let second = backfill_deps_and_sigs(&db_path).expect("no engine error");
        match second {
            MathematicalOutcome::Accepted(r) => {
                assert_eq!(r.declarations_scanned, 0);
                assert_eq!(r.sigs_inserted, 0);
                assert_eq!(r.deps_inserted, 0);
                assert!(r.index_coverage_complete);
            }
            other => panic!("expected idempotent backfill, got {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn query_deps_distinguishes_resolved_stale_and_external_missing() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dep_status_test_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("statuses.sqlite");

        let corpus = concat!(
            r#"{"module":"M","name":"M.root","kind":"theorem","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["M.active","M.stale","Ext.missing"],"deps_body":[]}"#,
            "\n",
            r#"{"module":"M","name":"M.active","kind":"def","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":[],"deps_body":[]}"#,
            "\n",
            r#"{"module":"M","name":"M.stale","kind":"def","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":[],"deps_body":[]}"#,
            "\n"
        );
        let _ = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "Lean 4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "p".to_owned(),
                source_sha256: "s".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("ingest ok");
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec("UPDATE declaration SET stale=1 WHERE name='M.stale';").unwrap();
        }

        let fwd = query_deps(&db_path, "M.root", "forward", 1, 20).expect("no engine error");
        match fwd {
            MathematicalOutcome::Accepted(d) => {
                let status_by_name = |nm: &str| {
                    d.node_details
                        .iter()
                        .find(|n| n.name == nm)
                        .map(|n| n.status.as_str())
                };
                assert_eq!(status_by_name("M.root"), Some("resolved"));
                assert_eq!(status_by_name("M.active"), Some("resolved"));
                assert_eq!(status_by_name("M.stale"), Some("stale"));
                assert_eq!(status_by_name("Ext.missing"), Some("external_or_missing"));
                assert_eq!(d.status_counts.get("resolved").copied(), Some(2));
                assert_eq!(d.status_counts.get("stale").copied(), Some(1));
                assert_eq!(d.status_counts.get("external_or_missing").copied(), Some(1));
            }
            other => panic!("expected accepted deps report, got {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r01_historical_v4_db_refuses_incomplete_analysis() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r01_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("missing_tables.sqlite");
        let rec = r#"{"module":"M","name":"M.a","kind":"theorem","level_params":[],"type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Nat"],"deps_body":[]}"#;
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec(SCHEMA_SQL).unwrap();
            db.exec("DROP TABLE decl_dep; DROP TABLE decl_structural_sig; PRAGMA user_version=4;")
                .unwrap();
            let mut ins = db.prepare(
                "INSERT INTO declaration(module,name,kind,owner,universe_count,exact_key,type_key,skeleton_key,record_json,stale) VALUES('M','M.a','theorem','',0,'e','t','s',?,0)",
            ).unwrap();
            ins.bind_text(1, rec).unwrap();
            let _ = ins.step().unwrap();
        }
        assert!(matches!(
            analyze_families(&db_path, 2, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));
        assert!(matches!(
            query_deps(&db_path, "M.a", "forward", 1, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));

        // Tables exist, but sig table is empty -> still refuses.
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec(SCHEMA_SQL).unwrap();
        }
        assert!(matches!(
            analyze_families(&db_path, 2, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));
        assert!(matches!(
            query_deps(&db_path, "M.a", "forward", 1, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r02_reingest_duplicate_backfills_missing_sigs_and_deps() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r02_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("dup_backfill.sqlite");
        let corpus = concat!(
            r#"{"module":"M","name":"M.dup","kind":"theorem","level_params":[],"type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Nat","Eq"],"deps_body":[]}"#,
            "\n"
        );
        let cfg = IngestConfig {
            db_path: db_path.clone(),
            compiler_identity: "Lean 4.33.0".to_owned(),
            exporter_identity: "ExportIR".to_owned(),
            proof_body_policy: "omitted".to_owned(),
            package: "pkg".to_owned(),
            source_sha256: "s1".to_owned(),
            owner: String::new(),
            batch_size: 10,
            resume: true,
            budget: Budget::unbounded(),
        };
        let _ = ingest_jsonl(Cursor::new(corpus), &cfg).expect("initial ingest");
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec("DELETE FROM decl_dep; DELETE FROM decl_structural_sig;").unwrap();
        }
        assert!(matches!(
            analyze_families(&db_path, 2, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));
        let re = ingest_jsonl(Cursor::new(corpus), &cfg).expect("duplicate reingest");
        match re {
            MathematicalOutcome::Accepted(r) => {
                assert_eq!(r.declarations_inserted, 0);
                assert_eq!(r.declarations_duplicate, 1);
                assert_eq!(r.sigs_inserted, 1);
                assert_eq!(r.deps_inserted, 2);
            }
            other => panic!("expected accepted duplicate backfill, got {other:?}"),
        }
        let fam = analyze_families(&db_path, 2, 10).expect("analysis after backfill");
        assert!(matches!(
            fam,
            MathematicalOutcome::Accepted(f) if f.index_coverage_complete && f.total_dep_edges == 2
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r03_backfill_is_idempotent() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r03_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("idem.sqlite");
        let corpus = concat!(
            r#"{"module":"M","name":"M.x","kind":"def","level_params":[],"type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Nat"],"deps_body":[]}"#,
            "\n"
        );
        let cfg = IngestConfig {
            db_path: db_path.clone(),
            compiler_identity: "Lean 4.33.0".to_owned(),
            exporter_identity: "ExportIR".to_owned(),
            proof_body_policy: "omitted".to_owned(),
            package: "pkg".to_owned(),
            source_sha256: "s1".to_owned(),
            owner: String::new(),
            batch_size: 10,
            resume: true,
            budget: Budget::unbounded(),
        };
        let _ = ingest_jsonl(Cursor::new(corpus), &cfg).expect("initial ingest");
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec("DELETE FROM decl_dep; DELETE FROM decl_structural_sig;").unwrap();
        }
        let b1 = backfill_deps_and_sigs(&db_path).expect("first backfill");
        assert!(matches!(
            b1,
            MathematicalOutcome::Accepted(r)
                if r.declarations_scanned == 1 && r.sigs_inserted == 1 && r.deps_inserted == 1 && r.index_coverage_complete
        ));
        let b2 = backfill_deps_and_sigs(&db_path).expect("second backfill");
        assert!(matches!(
            b2,
            MathematicalOutcome::Accepted(r)
                if r.declarations_scanned == 0 && r.sigs_inserted == 0 && r.deps_inserted == 0 && r.index_coverage_complete
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r04_query_deps_no_dangling_edges_under_truncation() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r04_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("trunc.sqlite");
        let corpus = concat!(
            r#"{"module":"M","name":"A","kind":"def","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["B"],"deps_body":[]}"#,
            "\n",
            r#"{"module":"M","name":"B","kind":"def","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["C"],"deps_body":[]}"#,
            "\n",
            r#"{"module":"M","name":"C","kind":"def","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":[],"deps_body":[]}"#,
            "\n"
        );
        let _ = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "Lean 4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "pkg".to_owned(),
                source_sha256: "s1".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("ingest ok");

        // Counterexample: A -> B with max_nodes = 1 must not emit a dangling edge.
        let r1 = query_deps(&db_path, "A", "forward", 3, 1).expect("query ok");
        match r1 {
            MathematicalOutcome::Accepted(d) => {
                assert_eq!(d.nodes.len(), 1);
                assert!(d.edges.is_empty());
                assert!(d.truncated);
                assert!(d.boundary_edges_omitted >= 1);
            }
            other => panic!("expected accepted truncated report, got {other:?}"),
        }

        // Chain A -> B -> C with max_nodes = 2: every edge endpoint is in nodes.
        let r2 = query_deps(&db_path, "A", "forward", 3, 2).expect("query ok");
        match r2 {
            MathematicalOutcome::Accepted(d) => {
                assert_eq!(d.nodes.len(), 2);
                assert!(d.truncated);
                assert!(d.boundary_edges_omitted >= 1);
                let node_set: std::collections::BTreeSet<&str> =
                    d.nodes.iter().map(String::as_str).collect();
                for e in &d.edges {
                    assert!(node_set.contains(e.from_name.as_str()));
                    assert!(node_set.contains(e.to_name.as_str()));
                }
            }
            other => panic!("expected accepted truncated report, got {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r05_same_name_distinct_environments_remain_distinguishable() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r05_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("multi_env.sqlite");
        let corpus_a = concat!(
            r#"{"module":"Shared","name":"Shared.thm","kind":"theorem","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Dep.A"],"deps_body":[]}"#,
            "\n"
        );
        let corpus_b = concat!(
            r#"{"module":"Shared","name":"Shared.thm","kind":"theorem","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Dep.B"],"deps_body":[]}"#,
            "\n"
        );
        let _ = ingest_jsonl(
            Cursor::new(corpus_a),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "pkg_a".to_owned(),
                source_sha256: "sa".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("ingest a");
        let _ = ingest_jsonl(
            Cursor::new(corpus_b),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "4.36.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "pkg_b".to_owned(),
                source_sha256: "sb".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("ingest b");

        // Unscoped query keeps both environments distinct with non-mixed edges.
        let both = query_deps(&db_path, "Shared.thm", "forward", 1, 20).expect("both ok");
        match both {
            MathematicalOutcome::Accepted(d) => {
                let roots: Vec<&DepNodeInfo> = d
                    .node_details
                    .iter()
                    .filter(|n| n.name == "Shared.thm")
                    .collect();
                assert_eq!(roots.len(), 2);
                assert_ne!(roots[0].node_id, roots[1].node_id);
                let root_a = roots
                    .iter()
                    .find(|n| n.package.as_deref() == Some("pkg_a"))
                    .unwrap();
                let root_b = roots
                    .iter()
                    .find(|n| n.package.as_deref() == Some("pkg_b"))
                    .unwrap();
                let targets_a: Vec<&str> = d
                    .edges
                    .iter()
                    .filter(|e| e.from_name == root_a.node_id)
                    .map(|e| e.to_name.as_str())
                    .collect();
                let targets_b: Vec<&str> = d
                    .edges
                    .iter()
                    .filter(|e| e.from_name == root_b.node_id)
                    .map(|e| e.to_name.as_str())
                    .collect();
                assert_eq!(targets_a, vec!["external:Dep.A"]);
                assert_eq!(targets_b, vec!["external:Dep.B"]);
            }
            other => panic!("expected accepted multi-env report, got {other:?}"),
        }

        // Scoped query isolates pkg_a@4.33.0.
        let scoped_a = query_deps_scoped(
            &db_path,
            "Shared.thm",
            "forward",
            1,
            20,
            Some("pkg_a"),
            Some("4.33.0"),
            None,
        )
        .expect("scoped ok");
        match scoped_a {
            MathematicalOutcome::Accepted(d) => {
                assert!(d.node_details.iter().any(|n| n.name == "Dep.A"));
                assert!(!d.node_details.iter().any(|n| n.name == "Dep.B"));
                assert_eq!(d.edges.len(), 1);
            }
            other => panic!("expected accepted scoped report, got {other:?}"),
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r09_existing_sig_missing_deps_refuses() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r09_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("sig_no_deps.sqlite");
        let corpus = concat!(
            r#"{"module":"M","name":"M.thm","kind":"theorem","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Dep.A","Dep.B"],"deps_body":[]}"#,
            "\n"
        );
        let _ = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "pkg".to_owned(),
                source_sha256: "s1".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("ingest ok");
        // Drop only decl_dep rows while preserving decl_structural_sig.
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec("DELETE FROM decl_dep;").unwrap();
        }
        assert!(matches!(
            analyze_families(&db_path, 2, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));
        assert!(matches!(
            query_deps(&db_path, "M.thm", "forward", 1, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r10_backfill_repairs_missing_deps_despite_existing_sig() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r10_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("repair_deps.sqlite");
        let corpus = concat!(
            r#"{"module":"M","name":"M.thm","kind":"theorem","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Dep.A","Dep.B"],"deps_body":[]}"#,
            "\n"
        );
        let _ = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "pkg".to_owned(),
                source_sha256: "s1".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("ingest ok");
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec("DELETE FROM decl_dep;").unwrap();
        }
        let b1 = backfill_deps_and_sigs(&db_path).expect("backfill ok");
        assert!(matches!(
            b1,
            MathematicalOutcome::Accepted(r)
                if r.declarations_scanned == 1
                    && r.sigs_inserted == 0
                    && r.deps_inserted == 2
                    && r.index_coverage_complete
        ));
        assert!(matches!(
            analyze_families(&db_path, 2, 10).expect("analysis ok"),
            MathematicalOutcome::Accepted(f) if f.index_coverage_complete && f.total_dep_edges == 2
        ));
        assert!(matches!(
            query_deps(&db_path, "M.thm", "forward", 1, 10).expect("deps ok"),
            MathematicalOutcome::Accepted(d) if d.index_coverage_complete && d.edges.len() == 2
        ));
        let b2 = backfill_deps_and_sigs(&db_path).expect("second backfill ok");
        assert!(matches!(
            b2,
            MathematicalOutcome::Accepted(r)
                if r.declarations_scanned == 0
                    && r.sigs_inserted == 0
                    && r.deps_inserted == 0
                    && r.index_coverage_complete
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r11_dependency_free_decl_passes_coverage() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r11_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("zero_deps.sqlite");
        let corpus = concat!(
            r#"{"module":"M","name":"M.leaf","kind":"axiom","type_tree":["sort",["0"]],"body_tree":null,"deps_type":[],"deps_body":[]}"#,
            "\n"
        );
        let _ = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "pkg".to_owned(),
                source_sha256: "s1".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("ingest ok");
        assert!(matches!(
            analyze_families(&db_path, 2, 10).expect("analysis ok"),
            MathematicalOutcome::Accepted(f) if f.index_coverage_complete && f.total_dep_edges == 0
        ));
        assert!(matches!(
            query_deps(&db_path, "M.leaf", "forward", 1, 10).expect("deps ok"),
            MathematicalOutcome::Accepted(d) if d.index_coverage_complete && d.edges.is_empty()
        ));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn dv_r12_equal_dep_count_different_set_refuses_and_backfill_repairs() {
        let dir = std::env::temp_dir().join(format!(
            "aleph_ir_dv_r12_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("dep_set_mismatch.sqlite");
        let corpus = concat!(
            r#"{"module":"M","name":"M.thm","kind":"theorem","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Dep.A","Dep.B"],"deps_body":[]}"#,
            "\n"
        );
        let _ = ingest_jsonl(
            Cursor::new(corpus),
            &IngestConfig {
                db_path: db_path.clone(),
                compiler_identity: "4.33.0".to_owned(),
                exporter_identity: "ExportIR".to_owned(),
                proof_body_policy: "omitted".to_owned(),
                package: "pkg".to_owned(),
                source_sha256: "s1".to_owned(),
                owner: String::new(),
                batch_size: 10,
                resume: true,
                budget: Budget::unbounded(),
            },
        )
        .expect("ingest ok");
        // Keep cardinality equal (2 == 2), but replace Dep.B with Dep.C.
        {
            let db = SqliteDb::open(&db_path).unwrap();
            db.exec("UPDATE decl_dep SET target_name='Dep.C' WHERE target_name='Dep.B';")
                .unwrap();
        }
        assert!(matches!(
            analyze_families(&db_path, 2, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));
        assert!(matches!(
            query_deps(&db_path, "M.thm", "forward", 1, 10).expect("refusal not error"),
            MathematicalOutcome::Refused(r) if r.code == "incomplete-index-coverage"
        ));
        let bf = backfill_deps_and_sigs(&db_path).expect("backfill ok");
        assert!(matches!(
            bf,
            MathematicalOutcome::Accepted(r)
                if r.declarations_scanned == 1 && r.index_coverage_complete
        ));
        let d = query_deps(&db_path, "M.thm", "forward", 1, 10).expect("deps ok");
        match d {
            MathematicalOutcome::Accepted(rep) => {
                let names: std::collections::BTreeSet<&str> =
                    rep.node_details.iter().map(|n| n.name.as_str()).collect();
                assert!(names.contains("Dep.A"));
                assert!(names.contains("Dep.B"));
                assert!(!names.contains("Dep.C"));
            }
            other => panic!("expected accepted deps report, got {other:?}"),
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
