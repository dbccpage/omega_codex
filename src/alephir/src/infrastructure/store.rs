//! Persistent SQLite store (`SCHEMA_VERSION = 4` compatible with `aleph_ir/index.py`).
//!
//! AuthorityEffect: None.
//!
//! Uses `infrastructure::sqlite_ffi` (`SqliteDb`, `Stmt`, `TxGuard`) with ZERO
//! `unsafe` blocks in this module. Domain key computation lives in `domain::ir_keys`
//! and `domain::expr`; workflow orchestration lives in `application::corpus_ops`.
//!
//! Invariants:
//! - WAL mode + foreign keys ON + `busy_timeout=5000` + explicit transactions.
//! - Refuses pre-existing databases with `PRAGMA user_version != 4` (never migrates in place).
//! - Immutable `expr_node` rows: `INSERT OR IGNORE` + full structural check on key match.

use crate::domain::conditions::{self, ConditionInput, ConditionRepository, NormalMatch};
use crate::domain::expr::{canonical_json, node_content_key, ExprInterner, StructuralSig};
use crate::domain::families::{self, FamilyKey, FamilyMetric, FamilyRepository};
use crate::domain::ir_keys::{
    build_scope_parts, record_dep_pairs, BackfillReport, DeclarationSummary, DepHub, DepNodeInfo,
    DependencyPairs, FamilyAnalysisReport, FamilyCluster, QueryFilter,
};
use crate::infrastructure::jsonl::{parse_json_bounded, MAX_JSON_DEPTH};
use crate::infrastructure::sqlite_ffi::{SqliteDb, Stmt, TxGuard};
use crate::outcome::{EngineError, RefusalReason};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

/// SQLite `user_version` of the corpus store (moved from `domain::ir_keys`).

/// The type tree of a stored record of either encoding (phase 10.1B). A
/// shared type too large to expand reads as absent, the same as a record
/// without a type: these readers skip such rows, as before.
fn stored_type_tree(rec: &Value) -> Option<Value> {
    let obj = rec.as_object()?;
    crate::domain::shared_expr::type_tree_of(obj, crate::domain::shared_expr::DEFAULT_TREE_NODES).ok().flatten()
}

pub const SCHEMA_VERSION: i32 = 5;

/// One active declaration row with its parsed export record.
pub(crate) struct ActiveRecord {
    pub decl_id: i64,
    pub module: String,
    pub name: String,
    pub kind: String,
    pub universe_count: i64,
    pub record: Value,
}

pub const SCHEMA_SQL: &str = r#"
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
CREATE TABLE IF NOT EXISTS ingest_generation(
  id INTEGER PRIMARY KEY,
  status TEXT NOT NULL CHECK(status IN ('open','published')),
  snapshot_digest TEXT);
CREATE TABLE IF NOT EXISTS declaration(
  id INTEGER PRIMARY KEY, module TEXT NOT NULL, name TEXT NOT NULL,
  kind TEXT, owner TEXT NOT NULL DEFAULT '',
  universe_count INTEGER, level_params_json TEXT,
  exact_key TEXT, type_key TEXT, skeleton_key TEXT, head_constant TEXT,
  type_root INTEGER REFERENCES expr_node(id),
  body_root INTEGER REFERENCES expr_node(id),
  record_json TEXT, module_build_id INTEGER REFERENCES module_build(id),
  evidence_version INTEGER NOT NULL DEFAULT 1, superseded_by INTEGER,
  stale INTEGER NOT NULL DEFAULT 0,
  pending_generation INTEGER REFERENCES ingest_generation(id));
CREATE INDEX IF NOT EXISTS decl_pending ON declaration(pending_generation)
  WHERE pending_generation IS NOT NULL;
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
CREATE TABLE IF NOT EXISTS decl_index_coverage(
  decl_id INTEGER PRIMARY KEY REFERENCES declaration(id),
  coverage_version INTEGER NOT NULL DEFAULT 1);
CREATE TRIGGER IF NOT EXISTS decl_cov_dep_ins AFTER INSERT ON decl_dep BEGIN
  DELETE FROM decl_index_coverage WHERE decl_id=NEW.decl_id; END;
CREATE TRIGGER IF NOT EXISTS decl_cov_dep_del AFTER DELETE ON decl_dep BEGIN
  DELETE FROM decl_index_coverage WHERE decl_id=OLD.decl_id; END;
CREATE TRIGGER IF NOT EXISTS decl_cov_dep_upd AFTER UPDATE ON decl_dep BEGIN
  DELETE FROM decl_index_coverage WHERE decl_id IN (OLD.decl_id, NEW.decl_id); END;
CREATE TRIGGER IF NOT EXISTS decl_cov_sig_del AFTER DELETE ON decl_structural_sig BEGIN
  DELETE FROM decl_index_coverage WHERE decl_id=OLD.decl_id; END;
CREATE TRIGGER IF NOT EXISTS decl_cov_sig_upd AFTER UPDATE ON decl_structural_sig BEGIN
  DELETE FROM decl_index_coverage WHERE decl_id IN (OLD.decl_id, NEW.decl_id); END;
CREATE TRIGGER IF NOT EXISTS decl_cov_decl_upd AFTER UPDATE OF record_json, type_root, id ON declaration BEGIN
  DELETE FROM decl_index_coverage WHERE decl_id IN (OLD.id, NEW.id); END;
CREATE TRIGGER IF NOT EXISTS decl_cov_decl_del BEFORE DELETE ON declaration BEGIN
  DELETE FROM decl_index_coverage WHERE decl_id=OLD.id; END;
"#;

/// Marks one declaration as index-covered: only when its structural
/// signature row exists. Callers invoke it only after reconciling `decl_dep`
/// against the dependency set recorded in `record_json` (ingest, backfill).
/// Any later change to the sig, the dep rows, or the record clears the mark
/// through the `decl_cov_*` triggers, in the same transaction.
pub(crate) const MARK_COVERED_SQL: &str =
    "INSERT OR IGNORE INTO decl_index_coverage(decl_id) SELECT ?1 WHERE EXISTS(SELECT 1 FROM decl_structural_sig WHERE decl_id=?1)";

pub const CONDITIONS_SCHEMA_SQL: &str = r#"
CREATE TABLE IF NOT EXISTS worker_condition(
  decl_id INTEGER, position INTEGER, role TEXT, key TEXT, canonical TEXT,
  PRIMARY KEY(decl_id, position));
CREATE INDEX IF NOT EXISTS condition_join ON worker_condition(role, key);
CREATE TABLE IF NOT EXISTS worker_normal(
  decl_id INTEGER PRIMARY KEY, bucket TEXT, normal TEXT, mapping TEXT, residual TEXT);
CREATE INDEX IF NOT EXISTS normal_join ON worker_normal(bucket);
CREATE TABLE IF NOT EXISTS worker_pair(
  lhs INTEGER, rhs INTEGER, kind TEXT, evidence TEXT,
  PRIMARY KEY(lhs, rhs, kind));
"#;

#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct ConditionIndexReport {
    pub db_path: String,
    pub declarations_indexed: usize,
    pub conditions_inserted: usize,
    pub normals_inserted: usize,
    pub lgg_pairs_inserted: usize,
    pub transport_pairs_inserted: usize,
}

#[derive(Clone, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct ConditionQueryHit {
    pub module: String,
    pub name: String,
}

/// Bounds of the `affected` reverse-dependency closure.
pub(crate) const AFFECTED_MAX_DEPTH: usize = 256;
pub(crate) const AFFECTED_MAX_NODES: usize = 100_000;

pub(crate) enum RefusalOrError {
    Refused(RefusalReason),
    Err(EngineError),
}

/// Capacity of the cross-declaration `node_key -> expr_node.id` cache.
pub(crate) const KEY_CACHE_LIMIT: usize = 131_072;

/// Bounded least-recently-used map (ALEPHIR_REFACTOR_003). Replaces the
/// former `HashMap` that was cleared wholesale at 32,768 entries, which
/// discarded every hot key at once. Eviction removes exactly the least
/// recently used entry; lookups and inserts are O(log n). A cache miss only
/// costs a SQL lookup, never correctness: every stored row was checked
/// against its full structure when first inserted.
pub(crate) struct BoundedLru<K: Ord + Clone + std::hash::Hash, V: Copy> {
    capacity: usize,
    tick: u64,
    map: HashMap<K, (V, u64)>,
    order: BTreeMap<u64, K>,
}

impl<K: Ord + Clone + std::hash::Hash, V: Copy> BoundedLru<K, V> {
    pub(crate) fn new(capacity: usize) -> Self {
        Self {
            capacity: capacity.max(1),
            tick: 0,
            map: HashMap::new(),
            order: BTreeMap::new(),
        }
    }

    #[allow(dead_code)]
    pub(crate) fn len(&self) -> usize {
        self.map.len()
    }

    pub(crate) fn get<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: std::borrow::Borrow<Q>,
        Q: std::hash::Hash + Eq + ?Sized,
    {
        self.tick += 1;
        let tick = self.tick;
        let entry = self.map.get_mut(key)?;
        let old = entry.1;
        entry.1 = tick;
        let value = entry.0;
        if let Some(k) = self.order.remove(&old) {
            self.order.insert(tick, k);
        }
        Some(value)
    }

    pub(crate) fn insert(&mut self, key: K, value: V) {
        self.tick += 1;
        let tick = self.tick;
        if let Some(entry) = self.map.get_mut(&key) {
            let old = entry.1;
            *entry = (value, tick);
            self.order.remove(&old);
            self.order.insert(tick, key);
            return;
        }
        if self.map.len() >= self.capacity {
            if let Some((_, oldest)) = self.order.pop_first() {
                self.map.remove(&oldest);
            }
        }
        self.order.insert(tick, key.clone());
        self.map.insert(key, (value, tick));
    }
}

pub(crate) const DEP_NODE_COLUMNS: &str =
    "d.id,d.module,d.name,COALESCE(m.package,''),COALESCE(m.checked_toolchain,''),COALESCE(m.import_closure_digest,'')";

const DEP_ENV_COLUMNS: &str =
    "CASE WHEN m.import_closure_digest LIKE 'build/v1:%' THEN SUBSTR(m.import_closure_digest,10,64) ELSE '' END";

const DEP_ENV_FILTER: &str =
    "COALESCE(m.checked_toolchain,'')=? AND (CASE WHEN m.import_closure_digest LIKE 'build/v1:%' THEN SUBSTR(m.import_closure_digest,10,64) ELSE '' END)=? AND (?!='' OR COALESCE(m.package,'')=?)";

pub(crate) struct CorpusStore {
    db: SqliteDb,
}

impl CorpusStore {
    pub(crate) fn open(path: &Path) -> Result<Self, EngineError> {
        Ok(Self {
            db: SqliteDb::open(path)?,
        })
    }

    /// Read-only connection for query commands (`query`, `inspect`,
    /// `analyze-families`, `deps`, condition queries): never creates the file.
    pub(crate) fn open_readonly(path: &Path) -> Result<Self, EngineError> {
        Ok(Self {
            db: SqliteDb::open_readonly(path)?,
        })
    }

    pub(crate) fn db(&self) -> &SqliteDb {
        &self.db
    }

    #[cfg(test)]
    pub(crate) fn exec(&self, sql: &str) -> Result<(), EngineError> {
        self.db.exec(sql)
    }

    pub(crate) fn begin_read(&self) -> Result<TxGuard<'_>, EngineError> {
        self.db.begin_read()
    }

    pub(crate) fn begin_immediate(&self) -> Result<TxGuard<'_>, EngineError> {
        self.db.begin_immediate()
    }

    pub(crate) fn init_schema(&self) -> Result<(), RefusalOrError> {
        let tx = self.db.begin_immediate().map_err(RefusalOrError::Err)?;
        let has_core = {
            let mut st = self
                .db
                .prepare("SELECT COUNT(*) FROM sqlite_master WHERE type='table' AND name IN ('expr_node','declaration','module_build')")
                .map_err(RefusalOrError::Err)?;
            match st.step().map_err(RefusalOrError::Err)? {
                true => st.col_i64(0) > 0,
                false => false,
            }
        };
        let version = {
            let mut st = self
                .db
                .prepare("PRAGMA user_version")
                .map_err(RefusalOrError::Err)?;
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
        self.db.exec(SCHEMA_SQL).map_err(RefusalOrError::Err)?;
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
        self.db
            .exec(&format!("PRAGMA user_version={SCHEMA_VERSION};"))
            .map_err(RefusalOrError::Err)?;
        tx.commit().map_err(RefusalOrError::Err)
    }

    fn ensure_snapshot_column(&self, col_name: &str, col_def: &str) -> Result<(), EngineError> {
        let mut st = self.db.prepare("PRAGMA table_info(corpus_snapshot)")?;
        while st.step()? {
            if st.col_text(1) == col_name {
                return Ok(());
            }
        }
        drop(st);
        self.db.exec(&format!(
            "ALTER TABLE corpus_snapshot ADD COLUMN {col_name} {col_def};"
        ))
    }

    pub(crate) fn check_existing_schema(&self) -> Result<(), RefusalOrError> {
        let mut st = self
            .db
            .prepare("PRAGMA user_version")
            .map_err(RefusalOrError::Err)?;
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

    /// Index coverage from the transactional `decl_index_coverage` flags
    /// (ALEPHIR_REFACTOR_003): two indexed counts and one anti-join, no
    /// `record_json` parse and no per-declaration dependency query.
    /// Equivalent to [`Self::audit_index_coverage_full`] on every database
    /// written by this engine (flags are set only after the full comparison
    /// and cleared by triggers on any later change); the full audit is kept
    /// as corroboration and is run by the tests on every fixture.
    pub(crate) fn check_index_coverage(&self) -> Result<(usize, usize, usize), RefusalOrError> {
        let table_count = {
            let mut st = self
                .db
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
        let has_flags = self
            .scalar_count(
                "SELECT COUNT(*) FROM sqlite_master WHERE type='table' AND name='decl_index_coverage'",
            )
            .map_err(RefusalOrError::Err)?
            > 0;
        if !has_flags {
            return Err(RefusalOrError::Refused(RefusalReason {
                code: "incomplete-index-coverage".to_owned(),
                detail: "database has no decl_index_coverage flags (written before ALEPHIR_REFACTOR_003); run `aleph-ir backfill` first".to_owned(),
            }));
        }
        let total_active = self
            .scalar_count(
                "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL",
            )
            .map_err(RefusalOrError::Err)?;
        let indexed_sig = self
            .scalar_count(
                "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL",
            )
            .map_err(RefusalOrError::Err)?;
        let missing_sig = total_active.saturating_sub(indexed_sig);
        let unflagged = self
            .scalar_count(
                "SELECT COUNT(*) FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND NOT EXISTS (SELECT 1 FROM decl_index_coverage c WHERE c.decl_id=d.id)",
            )
            .map_err(RefusalOrError::Err)?;
        if missing_sig > 0 || unflagged > 0 {
            return Err(RefusalOrError::Refused(RefusalReason {
                code: "incomplete-index-coverage".to_owned(),
                detail: format!(
                    "{missing_sig} missing signatures and {unflagged} missing or mismatched dependency sets across {total_active} active declarations; run `aleph-ir backfill` first"
                ),
            }));
        }
        Ok((total_active, indexed_sig, missing_sig))
    }

    /// Full audit (the pre-ALEPHIR_REFACTOR_003 check): parses every active
    /// `record_json` and compares its dependency set with `decl_dep`. O(N)
    /// JSON parses plus N dependency queries; kept as the corroborating
    /// check for the flag-based [`Self::check_index_coverage`].
    #[allow(dead_code)]
    pub(crate) fn audit_index_coverage_full(
        &self,
    ) -> Result<(usize, usize, usize), RefusalOrError> {
        let table_count = {
            let mut st = self
                .db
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
        let total_active = self
            .scalar_count(
                "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL",
            )
            .map_err(RefusalOrError::Err)?;
        let indexed_sig = self
            .scalar_count(
                "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL",
            )
            .map_err(RefusalOrError::Err)?;
        let missing_sig = total_active.saturating_sub(indexed_sig);

        let mut indexed_deps = prepare_indexed_deps(&self.db).map_err(RefusalOrError::Err)?;
        let mut dep_mismatch_decls = 0usize;
        {
            let mut st = self
                .db
                .prepare(
                    "SELECT d.id, d.record_json FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL",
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

    pub(crate) fn scalar_count(&self, sql: &str) -> Result<usize, EngineError> {
        let mut st = self.db.prepare(sql)?;
        if st.step()? {
            Ok(st.col_i64(0).max(0) as usize)
        } else {
            Ok(0)
        }
    }

    pub(crate) fn ensure_module_build(
        &self,
        module: &str,
        package: &str,
        source_sha256: &str,
        checked_toolchain: &str,
        build_scope: &str,
    ) -> Result<i64, EngineError> {
        let mut ins = self.db.prepare(
            "INSERT OR IGNORE INTO module_build(module,package,source_sha256,import_closure_digest,checked_toolchain,compile_status,extraction_status,attempt_seq,evidence_version) VALUES(?,?,?,?,?,'assumed_present','extracted',1,1)",
        )?;
        let mut sel = self.db.prepare(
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
        Ok(self.db.last_insert_rowid())
    }

    /// Materialize the database as it stands in one read transaction
    /// (committed WAL contents included) into a new file with `VACUUM INTO`
    /// (review 1872 F4). The copy is the audit's input; its SHA-256 binds the
    /// logical snapshot, which a hash of the main file does not.
    pub(crate) fn snapshot_into(&self, dest: &Path) -> Result<(), EngineError> {
        let mut st = self.db.prepare("VACUUM INTO ?")?;
        st.bind_text(1, &dest.to_string_lossy())?;
        let _ = st.step()?;
        Ok(())
    }

    /// Open an ingest generation (review 1872 F3). Its declarations carry
    /// `pending_generation` and no default reader sees them until
    /// [`Self::publish_generation`] runs.
    pub(crate) fn open_generation(&self) -> Result<i64, EngineError> {
        let tx = self.db.begin_immediate()?;
        self.db.exec("INSERT INTO ingest_generation(status) VALUES('open')")?;
        let id = self.db.last_insert_rowid();
        tx.commit()?;
        Ok(id)
    }

    /// Publish a completed generation together with its snapshot row, in
    /// one transaction: its declarations become active, and declarations of
    /// generations that never completed stay unpublished.
    ///
    /// `claimed` lists every row this run wrote or adopted. Another run that
    /// met the same row while it was pending may have moved it to its own
    /// generation and then died; this run read that row in full, so it
    /// publishes it whoever holds it now.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn publish_generation(
        &self,
        generation: i64,
        claimed: &[i64],
        snapshot_digest: &str,
        compiler_identity: &str,
        exporter_identity: &str,
        proof_body_policy: &str,
        contract: &str,
        seen: usize,
        inserted: usize,
    ) -> Result<(), EngineError> {
        let tx = self.db.begin_immediate()?;
        self.record_snapshot(snapshot_digest, compiler_identity, exporter_identity, proof_body_policy, contract, seen, inserted)?;
        let mut up = self.db.prepare("UPDATE declaration SET pending_generation=NULL WHERE pending_generation=?")?;
        up.bind_i64(1, generation)?;
        let _ = up.step()?;
        drop(up);
        if (self.db.changes() as usize) < claimed.len() {
            let mut one = self.db.prepare("UPDATE declaration SET pending_generation=NULL WHERE id=? AND pending_generation IS NOT NULL")?;
            for id in claimed {
                one.reset()?;
                one.bind_i64(1, *id)?;
                let _ = one.step()?;
            }
        }
        let mut g = self.db.prepare("UPDATE ingest_generation SET status='published', snapshot_digest=? WHERE id=? AND status='open'")?;
        g.bind_text(1, snapshot_digest)?;
        g.bind_i64(2, generation)?;
        let _ = g.step()?;
        drop(g);
        if self.db.changes() != 1 {
            return Err(EngineError::new("generation-not-open", format!("ingest generation {generation} is not open")));
        }
        tx.commit()
    }

    pub(crate) fn record_snapshot(
        &self,
        snapshot_digest: &str,
        compiler_identity: &str,
        exporter_identity: &str,
        proof_body_policy: &str,
        contract: &str,
        seen: usize,
        inserted: usize,
    ) -> Result<(), EngineError> {
        let mut snap = self.db.prepare(
            "INSERT INTO corpus_snapshot(snapshot_digest,compiler_identity,exporter_identity,representation_version,corpus_contract_version,proof_body_policy,source_manifest_json,records_seen,records_inserted,status) VALUES(?,?,?,?,?,?, '{}', ?, ?, 'complete') ON CONFLICT(snapshot_digest,compiler_identity,exporter_identity) DO UPDATE SET representation_version=excluded.representation_version, corpus_contract_version=excluded.corpus_contract_version, records_seen=excluded.records_seen, records_inserted=excluded.records_inserted, status='complete'",
        )?;
        snap.bind_text(1, snapshot_digest)?;
        snap.bind_text(2, compiler_identity)?;
        snap.bind_text(3, exporter_identity)?;
        snap.bind_text(4, crate::domain::expr::REPRESENTATION_VERSION)?;
        snap.bind_text(5, contract)?;
        snap.bind_text(6, proof_body_policy)?;
        snap.bind_i64(7, seen as i64)?;
        snap.bind_i64(8, inserted as i64)?;
        let _ = snap.step()?;
        Ok(())
    }

    /// Visit every active declaration (`stale=0`, not superseded) in id order
    /// with its parsed `record_json`. Call inside `begin_read` for one
    /// snapshot. A record that does not parse is an error, never skipped.
    pub(crate) fn for_each_active_record<F>(&self, mut f: F) -> Result<(), EngineError>
    where
        F: FnMut(ActiveRecord) -> Result<(), EngineError>,
    {
        let mut st = self.db.prepare(
            "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),COALESCE(d.universe_count,0),COALESCE(d.record_json,'') FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL ORDER BY d.id ASC",
        )?;
        while st.step()? {
            let id = st.col_i64(0);
            let text = st.col_text(5);
            let record = parse_json_bounded(&text, MAX_JSON_DEPTH).map_err(|e| {
                EngineError::new(
                    "malformed-record",
                    format!("declaration {id}: record_json does not parse: {}", e.detail),
                )
            })?;
            f(ActiveRecord {
                decl_id: id,
                module: st.col_text(1),
                name: st.col_text(2),
                kind: st.col_text(3),
                universe_count: st.col_i64(4),
                record,
            })?;
        }
        Ok(())
    }

    pub(crate) fn resolve_expr(&self, root_id: i64) -> Result<Value, EngineError> {
        resolve_expr_iterative(&self.db, root_id)
    }

    pub(crate) fn query_declarations(
        &self,
        filter: &QueryFilter,
    ) -> Result<Vec<DeclarationSummary>, EngineError> {
        let mut clauses = vec!["d.stale=0", "d.superseded_by IS NULL", "d.pending_generation IS NULL"];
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
        let mut st = self.db.prepare(&sql)?;
        for (idx, val) in binds.iter().enumerate() {
            st.bind_text((idx + 1) as i32, val)?;
        }
        st.bind_i64((binds.len() + 1) as i32, limit)?;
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
        Ok(out)
    }

    pub(crate) fn find_declaration_row(
        &self,
        id: Option<i64>,
        name: Option<&str>,
        module: Option<&str>,
    ) -> Result<Result<Option<InspectedDeclRow>, RefusalReason>, EngineError> {
        let mut st = if let Some(target_id) = id {
            let mut s = self.db.prepare(
                "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),COALESCE(d.level_params_json,'[]'),d.type_root,d.body_root,COALESCE(d.record_json,'{}'),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE d.id=? LIMIT 1",
            )?;
            s.bind_i64(1, target_id)?;
            s
        } else if let Some(target_name) = name {
            if let Some(target_mod) = module {
                let mut s = self.db.prepare(
                    "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),COALESCE(d.level_params_json,'[]'),d.type_root,d.body_root,COALESCE(d.record_json,'{}'),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.name=? AND d.module=? ORDER BY d.id ASC LIMIT 2",
                )?;
                s.bind_text(1, target_name)?;
                s.bind_text(2, target_mod)?;
                s
            } else {
                let mut s = self.db.prepare(
                    "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),COALESCE(d.level_params_json,'[]'),d.type_root,d.body_root,COALESCE(d.record_json,'{}'),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.name=? ORDER BY d.id ASC LIMIT 2",
                )?;
                s.bind_text(1, target_name)?;
                s
            }
        } else {
            return Ok(Err(RefusalReason {
                code: "missing-selector".to_owned(),
                detail: "supply --id or --name to inspect".to_owned(),
            }));
        };

        if !st.step()? {
            return Ok(Ok(None));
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
            return Ok(Err(RefusalReason {
                code: "ambiguous-declaration".to_owned(),
                detail: "more than one active declaration matches; use query and inspect by ID"
                    .to_owned(),
            }));
        }
        Ok(Ok(Some(InspectedDeclRow {
            summary,
            level_params,
            type_root,
            body_root,
            record_json,
        })))
    }

    pub(crate) fn analyze_families_report(
        &self,
        db_path: &Path,
        min_cluster: usize,
        limit: usize,
        total_active_decls: usize,
        indexed_sig_decls: usize,
        missing_sig_decls: usize,
    ) -> Result<FamilyAnalysisReport, EngineError> {
        families::analyze_families(
            &mut SqlFamilyRepository { db: &self.db },
            db_path.to_string_lossy().into_owned(),
            min_cluster,
            limit,
            families::Coverage {
                total_active_decls,
                indexed_sig_decls,
                missing_sig_decls,
            },
        )
    }

    pub(crate) fn lookup_dep_roots(
        &self,
        name: &str,
        bound_nodes: usize,
        package: Option<&str>,
        toolchain: Option<&str>,
        decl_id: Option<i64>,
    ) -> Result<Result<Vec<DepNodeInfo>, RefusalReason>, EngineError> {
        let active = "d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL";
        let stale = "(d.stale!=0 OR d.superseded_by IS NOT NULL)";
        let declarations = "declaration d LEFT JOIN module_build m ON m.id=d.module_build_id";
        let mut roots = Vec::new();
        if let Some(target_id) = decl_id {
            let mut st = self.db.prepare(&format!(
                "SELECT {DEP_NODE_COLUMNS}, {stale} FROM {declarations} WHERE d.id=?"
            ))?;
            st.bind_i64(1, target_id)?;
            if !st.step()? {
                return Ok(Err(RefusalReason {
                    code: "not-found".to_owned(),
                    detail: format!("declaration id {target_id} not found"),
                }));
            }
            roots.push(read_dep_node(
                &st,
                if st.col_i64(6) != 0 {
                    "stale"
                } else {
                    "resolved"
                },
            ));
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
                let mut st = self.db.prepare(&format!(
                    "SELECT {DEP_NODE_COLUMNS} FROM {declarations} WHERE {predicate} AND {} ORDER BY d.id LIMIT {}",
                    filters.join(" AND "),
                    bound_nodes + 1,
                ))?;
                for (idx, val) in binds.iter().enumerate() {
                    st.bind_text((idx + 1) as i32, val)?;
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
        Ok(Ok(roots))
    }

    pub(crate) fn prepare_dep_cursor(&self) -> Result<DepCursor<'_>, EngineError> {
        let active = "d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL";
        let stale = "(d.stale!=0 OR d.superseded_by IS NOT NULL)";
        let declarations = "declaration d LEFT JOIN module_build m ON m.id=d.module_build_id";
        let callers = "decl_dep dd JOIN declaration d ON d.id=dd.decl_id LEFT JOIN module_build m ON m.id=d.module_build_id";

        let fwd = self.db.prepare(
            "SELECT target_name,slot FROM decl_dep WHERE decl_id=? ORDER BY target_name,slot",
        )?;
        let resolve = |status: &str| {
            self.db.prepare(&format!(
                "SELECT {DEP_NODE_COLUMNS} FROM {declarations}
                 WHERE {status} AND d.name=? AND {DEP_ENV_FILTER} ORDER BY d.id LIMIT 2",
            ))
        };
        let active_match = resolve(active)?;
        let stale_match = resolve(stale)?;
        let scoped_reverse = self.db.prepare(&format!(
            "SELECT {DEP_NODE_COLUMNS},dd.slot FROM {callers}
             WHERE {active} AND dd.target_name=? AND {DEP_ENV_FILTER} ORDER BY d.id,dd.slot",
        ))?;
        let external_reverse = self.db.prepare(&format!(
            "SELECT {DEP_NODE_COLUMNS},dd.slot FROM {callers}
             WHERE {active} AND dd.target_name=? AND ({DEP_ENV_COLUMNS})=''
             AND (? IS NULL OR m.package=?) AND (? IS NULL OR m.checked_toolchain=?) ORDER BY d.id,dd.slot",
        ))?;

        Ok(DepCursor {
            fwd,
            active_match,
            stale_match,
            scoped_reverse,
            external_reverse,
        })
    }

    pub(crate) fn backfill_all<F>(
        &self,
        db_path: &Path,
        mut compute_sig: F,
    ) -> Result<BackfillReport, EngineError>
    where
        F: FnMut(&Value) -> Result<StructuralSig, EngineError>,
    {
        let mut scan = self.db.prepare(
            "SELECT d.id,s.decl_id IS NULL FROM declaration d LEFT JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.id>? AND NOT EXISTS (SELECT 1 FROM decl_index_coverage c WHERE c.decl_id=d.id) ORDER BY d.id LIMIT 512",
        )?;
        let mut mark_covered = self.db.prepare(MARK_COVERED_SQL)?;
        let mut indexed_deps = prepare_indexed_deps(&self.db)?;
        let mut ins_sig = self.db.prepare(
            "INSERT OR IGNORE INTO decl_structural_sig(decl_id,conclusion_head,pi_depth,coercion_depth,stripped_type_key,coercion_stripped_key,basis_hint) VALUES(?,?,?,?,?,?,?)",
        )?;
        let mut del_dep = self.db.prepare("DELETE FROM decl_dep WHERE decl_id=?")?;
        let mut ins_dep = self
            .db
            .prepare("INSERT OR IGNORE INTO decl_dep(decl_id,target_name,slot) VALUES(?,?,?)")?;
        let mut declarations_scanned = 0;
        let mut sigs_inserted = 0;
        let mut deps_inserted = 0;
        let mut cursor = 0;
        loop {
            let tx = self.db.begin_immediate()?;
            scan.reset()?;
            scan.bind_i64(1, cursor)?;
            let mut batch = Vec::new();
            while scan.step()? {
                batch.push((scan.col_i64(0), scan.col_i64(1) != 0));
            }
            if batch.is_empty() {
                break;
            }
            let mut record = self
                .db
                .prepare("SELECT record_json FROM declaration WHERE id=?")?;
            for (decl_id, needs_sig) in batch {
                cursor = decl_id;
                record.reset()?;
                record.bind_i64(1, decl_id)?;
                if !record.step()? {
                    continue;
                }
                let Ok(row) = parse_json_bounded(&record.col_text(0), MAX_JSON_DEPTH) else {
                    continue;
                };
                let expected = record_dep_pairs(&row);
                let actual = indexed_dep_pairs(&mut indexed_deps, decl_id)?;
                if needs_sig || expected.as_ref().is_some_and(|deps| deps != &actual) {
                    declarations_scanned += 1;
                }
                let type_tree = if needs_sig { stored_type_tree(&row) } else { None };
                if let Some(type_tree) = type_tree.as_ref() {
                    let sig = compute_sig(type_tree)?;
                    ins_sig.reset()?;
                    ins_sig.bind_i64(1, decl_id)?;
                    ins_sig.bind_opt_text(2, sig.conclusion_head.as_deref())?;
                    ins_sig.bind_i64(3, sig.pi_depth as i64)?;
                    ins_sig.bind_i64(4, sig.coercion_depth as i64)?;
                    ins_sig.bind_text(5, &sig.stripped_type_key)?;
                    ins_sig.bind_text(6, &sig.coercion_stripped_key)?;
                    ins_sig.bind_text(7, &sig.basis_hint)?;
                    let _ = ins_sig.step()?;
                    sigs_inserted += self.db.changes().max(0) as usize;
                }
                if let Some(deps) = expected {
                    deps_inserted += reconcile_deps(
                        &self.db,
                        &mut ins_dep,
                        &mut del_dep,
                        decl_id,
                        &actual,
                        &deps,
                    )?;
                    mark_covered.reset()?;
                    mark_covered.bind_i64(1, decl_id)?;
                    let _ = mark_covered.step()?;
                }
            }
            tx.commit()?;
        }

        let _snapshot = self.db.begin_read()?;
        let total_active_decls = self.scalar_count(
            "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL",
        )?;
        let indexed_sig_decls = self.scalar_count(
            "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL",
        )?;
        let missing_sig_decls = total_active_decls.saturating_sub(indexed_sig_decls);
        let index_coverage_complete = match self.check_index_coverage() {
            Ok(_) => true,
            Err(RefusalOrError::Refused(_)) => false,
            Err(RefusalOrError::Err(e)) => return Err(e),
        };
        Ok(BackfillReport {
            db_path: db_path.to_string_lossy().into_owned(),
            schema_version: SCHEMA_VERSION,
            declarations_scanned,
            sigs_inserted,
            deps_inserted,
            total_active_decls,
            indexed_sig_decls,
            missing_sig_decls,
            index_coverage_complete,
        })
    }

    pub(crate) fn index_conditions(
        &self,
        db_path: &Path,
    ) -> Result<ConditionIndexReport, EngineError> {
        self.db.exec(CONDITIONS_SCHEMA_SQL)?;
        let tx = self.db.begin_immediate()?;

        // Raw rows first (as before the move); records are parsed one at a
        // time while the policy runs, so only one type tree per row is live.
        let mut rows: Vec<(i64, String, i64, String, String)> = Vec::new();
        {
            let mut st = self.db.prepare(
                "SELECT id, COALESCE(kind,''), COALESCE(universe_count,0), COALESCE(skeleton_key,''), COALESCE(record_json,'{}') FROM declaration WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL ORDER BY id ASC",
            )?;
            while st.step()? {
                rows.push((
                    st.col_i64(0),
                    st.col_text(1),
                    st.col_i64(2),
                    st.col_text(3),
                    st.col_text(4),
                ));
            }
        }
        // Rows whose record does not parse or has no type are skipped (not
        // indexed), as before the policy moved to the domain.
        let decls = rows.into_iter().filter_map(
            |(decl_id, kind, universe_count, skeleton_key, rec_json)| {
                let rec = parse_json_bounded(&rec_json, MAX_JSON_DEPTH).ok()?;
                let type_tree = stored_type_tree(&rec)?;
                Some(ConditionInput {
                    decl_id,
                    kind,
                    universe_count,
                    skeleton_key,
                    type_tree,
                })
            },
        );

        let mut repo = SqlConditionRepository {
            ins_cond: self.db.prepare(
                "INSERT OR REPLACE INTO worker_condition(decl_id, position, role, key, canonical) VALUES(?,?,?,?,?)",
            )?,
            ins_norm: self.db.prepare(
                "INSERT OR REPLACE INTO worker_normal(decl_id, bucket, normal, mapping, residual) VALUES(?,?,?,?,?)",
            )?,
            sel_match: self.db.prepare(
                "SELECT d.id, d.record_json, COALESCE(d.universe_count,0) FROM worker_normal n JOIN declaration d ON d.id=n.decl_id WHERE n.bucket=? AND n.normal=? AND d.id!=? AND d.id<? AND d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL ORDER BY d.id ASC LIMIT 1",
            )?,
            ins_pair: self.db.prepare(
                "INSERT OR REPLACE INTO worker_pair(lhs, rhs, kind, evidence) VALUES(?,?,?,?)",
            )?,
        };
        let counts = conditions::index_conditions(&mut repo, decls)?;
        drop(repo);
        tx.commit()?;

        Ok(ConditionIndexReport {
            db_path: db_path.to_string_lossy().into_owned(),
            declarations_indexed: counts.declarations_indexed,
            conditions_inserted: counts.conditions_inserted,
            normals_inserted: counts.normals_inserted,
            lgg_pairs_inserted: counts.lgg_pairs_inserted,
            transport_pairs_inserted: counts.transport_pairs_inserted,
        })
    }

    pub(crate) fn query_conditions(
        &self,
        kind: &str,
        name: &str,
    ) -> Result<Result<Vec<ConditionQueryHit>, RefusalReason>, EngineError> {
        let active_a = "a.stale=0 AND a.superseded_by IS NULL AND a.pending_generation IS NULL";
        let active_b = "b.stale=0 AND b.superseded_by IS NULL AND b.pending_generation IS NULL";
        let active_d = "d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL";
        let has_table = |tbl: &str| -> Result<bool, EngineError> {
            let mut st = self
                .db
                .prepare("SELECT COUNT(*) FROM sqlite_master WHERE type='table' AND name=?")?;
            st.bind_text(1, tbl)?;
            Ok(st.step()? && st.col_i64(0) > 0)
        };

        let mut out = Vec::new();
        match kind {
            "domain" | "conclusion" | "instance" => {
                if !has_table("worker_condition")? {
                    return Ok(Err(RefusalReason::generalization_refused(
                        "conditions-not-indexed",
                        "worker_condition table missing; run `aleph-ir generalize --mode index-conditions` first",
                    )));
                }
                let mut st = self.db.prepare(&format!(
                    "SELECT DISTINCT b.module, b.name FROM declaration a \
                     JOIN worker_condition x ON x.decl_id=a.id \
                     JOIN worker_condition y ON x.role=y.role AND x.key=y.key AND x.canonical=y.canonical \
                     JOIN declaration b ON y.decl_id=b.id \
                     WHERE x.role=? AND a.name=? AND a.id!=b.id AND {active_a} AND {active_b} ORDER BY 1,2"
                ))?;
                st.bind_text(1, kind)?;
                st.bind_text(2, name)?;
                while st.step()? {
                    out.push(ConditionQueryHit {
                        module: st.col_text(0),
                        name: st.col_text(1),
                    });
                }
            }
            "proof" | "value" | "type" => {
                if !has_table("decl_dep")? {
                    return Ok(Err(RefusalReason::generalization_refused(
                        "incomplete-index-coverage",
                        "decl_dep table missing; run `aleph-ir backfill` first",
                    )));
                }
                let mut st = self.db.prepare(&format!(
                    "SELECT DISTINCT d.module, d.name FROM declaration d \
                     JOIN decl_dep e ON d.id=e.decl_id \
                     WHERE {active_d} AND e.target_name=? AND \
                     (CASE WHEN e.slot='type' THEN 'type' WHEN d.kind IN ('theorem','thm') THEN 'proof' ELSE 'value' END)=? \
                     ORDER BY 1,2"
                ))?;
                st.bind_text(1, name)?;
                st.bind_text(2, kind)?;
                while st.step()? {
                    out.push(ConditionQueryHit {
                        module: st.col_text(0),
                        name: st.col_text(1),
                    });
                }
            }
            "affected" => {
                if !has_table("decl_dep")? {
                    return Ok(Err(RefusalReason::generalization_refused(
                        "incomplete-index-coverage",
                        "decl_dep table missing; run `aleph-ir backfill` first",
                    )));
                }
                // Bounded breadth-first reverse-dependency closure
                // (ALEPHIR_REFACTOR_003): replaces an unbounded recursive
                // CTE. Exceeding a bound refuses; a partial closure is never
                // returned as if it were complete.
                let mut callers_of = self.db.prepare(&format!(
                    "SELECT DISTINCT d.name FROM decl_dep e JOIN declaration d ON d.id=e.decl_id \
                     WHERE e.target_name=? AND {active_d}"
                ))?;
                let mut visited: BTreeSet<String> = BTreeSet::new();
                visited.insert(name.to_owned());
                let mut frontier: Vec<String> = vec![name.to_owned()];
                let mut depth = 0usize;
                while !frontier.is_empty() {
                    if depth >= AFFECTED_MAX_DEPTH {
                        return Ok(Err(RefusalReason::generalization_refused(
                            "affected-query-budget",
                            format!("reverse-dependency closure of {name:?} is deeper than {AFFECTED_MAX_DEPTH} levels"),
                        )));
                    }
                    let mut next = Vec::new();
                    for target in &frontier {
                        callers_of.reset()?;
                        callers_of.bind_text(1, target)?;
                        while callers_of.step()? {
                            let caller = callers_of.col_text(0);
                            if visited.insert(caller.clone()) {
                                if visited.len() > AFFECTED_MAX_NODES {
                                    return Ok(Err(RefusalReason::generalization_refused(
                                        "affected-query-budget",
                                        format!("reverse-dependency closure of {name:?} exceeds {AFFECTED_MAX_NODES} names"),
                                    )));
                                }
                                next.push(caller);
                            }
                        }
                    }
                    frontier = next;
                    depth += 1;
                }
                let mut by_name = self.db.prepare(&format!(
                    "SELECT d.module, d.name FROM declaration d WHERE d.name=? AND {active_d}"
                ))?;
                let mut rows: BTreeSet<(String, String)> = BTreeSet::new();
                for n in &visited {
                    by_name.reset()?;
                    by_name.bind_text(1, n)?;
                    while by_name.step()? {
                        rows.insert((by_name.col_text(0), by_name.col_text(1)));
                    }
                }
                for (module, name) in rows {
                    out.push(ConditionQueryHit { module, name });
                }
            }
            "skeleton" => {
                let mut st = self.db.prepare(&format!(
                    "SELECT DISTINCT b.module, b.name FROM declaration a \
                     JOIN declaration b USING(skeleton_key) \
                     WHERE a.name=? AND a.id!=b.id AND {active_a} AND {active_b} ORDER BY 1,2"
                ))?;
                st.bind_text(1, name)?;
                while st.step()? {
                    out.push(ConditionQueryHit {
                        module: st.col_text(0),
                        name: st.col_text(1),
                    });
                }
            }
            "mechanism" => {
                if has_table("reconstruction_attempt")? {
                    let mut st = self.db.prepare(&format!(
                        "SELECT DISTINCT b.module, b.name FROM declaration a \
                         JOIN reconstruction_attempt x ON a.id=x.decl_id \
                         JOIN reconstruction_attempt y ON x.construction=y.construction AND y.verifier_sha256=x.verifier_sha256 \
                         JOIN declaration b ON b.id=y.decl_id \
                         WHERE a.name=? AND a.id!=b.id AND {active_a} AND {active_b} ORDER BY 1,2"
                    ))?;
                    st.bind_text(1, name)?;
                    while st.step()? {
                        out.push(ConditionQueryHit {
                            module: st.col_text(0),
                            name: st.col_text(1),
                        });
                    }
                }
            }
            "generalization" => {
                if !has_table("worker_pair")? {
                    return Ok(Err(RefusalReason::generalization_refused(
                        "conditions-not-indexed",
                        "worker_pair table missing; run `aleph-ir generalize --mode index-conditions` first",
                    )));
                }
                let mut st = self.db.prepare(&format!(
                    "SELECT DISTINCT b.module, b.name FROM worker_pair p \
                     JOIN declaration a ON a.id IN (p.lhs, p.rhs) \
                     JOIN declaration b ON b.id IN (p.lhs, p.rhs) \
                     WHERE a.name=? AND a.id!=b.id AND p.kind='LGG' AND {active_a} AND {active_b} \
                     AND json_extract(p.evidence, '$.reconstructs')=1 ORDER BY 1,2"
                ))?;
                st.bind_text(1, name)?;
                while st.step()? {
                    out.push(ConditionQueryHit {
                        module: st.col_text(0),
                        name: st.col_text(1),
                    });
                }
            }
            "permutation" | "extra-true" => {
                if !has_table("worker_normal")? {
                    return Ok(Err(RefusalReason::generalization_refused(
                        "conditions-not-indexed",
                        "worker_normal table missing; run `aleph-ir generalize --mode index-conditions` first",
                    )));
                }
                let mut st = self.db.prepare(&format!(
                    "SELECT DISTINCT b.module, b.name FROM declaration a \
                     JOIN worker_normal x ON a.id=x.decl_id \
                     JOIN worker_normal y ON x.bucket=y.bucket AND x.normal=y.normal \
                     JOIN declaration b ON b.id=y.decl_id \
                     WHERE a.name=? AND a.id!=b.id AND {active_a} AND {active_b} AND \
                     ((?='permutation' AND json_array_length(x.mapping)=json_array_length(y.mapping) \
                       AND x.mapping!=y.mapping AND instr(x.mapping,'null')=0 AND instr(y.mapping,'null')=0) \
                      OR (?='extra-true' AND abs(json_array_length(x.mapping)-json_array_length(y.mapping))=1)) \
                     ORDER BY 1,2"
                ))?;
                st.bind_text(1, name)?;
                st.bind_text(2, kind)?;
                st.bind_text(3, kind)?;
                while st.step()? {
                    out.push(ConditionQueryHit {
                        module: st.col_text(0),
                        name: st.col_text(1),
                    });
                }
            }
            other => {
                return Ok(Err(RefusalReason::generalization_refused(
                    "invalid-query-kind",
                    format!("unknown condition query kind {other:?}"),
                )));
            }
        }
        Ok(Ok(out))
    }
}

pub(crate) struct InspectedDeclRow {
    pub summary: DeclarationSummary,
    pub level_params: Vec<String>,
    pub type_root: Option<i64>,
    pub body_root: Option<i64>,
    pub record_json: String,
}

pub(crate) struct DepCursor<'a> {
    pub fwd: Stmt<'a>,
    pub active_match: Stmt<'a>,
    pub stale_match: Stmt<'a>,
    pub scoped_reverse: Stmt<'a>,
    pub external_reverse: Stmt<'a>,
}

impl<'a> DepCursor<'a> {
    pub(crate) fn forward_neighbors(
        &mut self,
        cur: &DepNodeInfo,
    ) -> Result<Vec<(DepNodeInfo, String)>, EngineError> {
        let Some(id) = cur.decl_id else {
            return Ok(Vec::new());
        };
        self.fwd.reset()?;
        self.fwd.bind_i64(1, id)?;
        let mut out = Vec::new();
        while self.fwd.step()? {
            let target = self.fwd.col_text(0);
            let slot = self.fwd.col_text(1);
            let mut neighbor = None;
            for (stmt, status) in [
                (&mut self.active_match, "resolved"),
                (&mut self.stale_match, "stale"),
            ] {
                bind_dep_domain(stmt, &target, cur)?;
                if stmt.step()? {
                    let found = read_dep_node(stmt, status);
                    neighbor = Some(if stmt.step()? {
                        external_node_info(&target, Some(cur), true)
                    } else {
                        found
                    });
                    break;
                }
            }
            out.push((
                neighbor.unwrap_or_else(|| external_node_info(&target, Some(cur), false)),
                slot,
            ));
        }
        Ok(out)
    }

    pub(crate) fn reverse_neighbors(
        &mut self,
        cur: &DepNodeInfo,
        package: Option<&str>,
        toolchain: Option<&str>,
    ) -> Result<(Vec<(DepNodeInfo, String)>, bool), EngineError> {
        let mut out = Vec::new();
        if cur.status == "resolved" {
            bind_dep_domain(&mut self.active_match, &cur.name, cur)?;
            if self.active_match.step()? && self.active_match.step()? {
                return Ok((out, true));
            }
            bind_dep_domain(&mut self.scoped_reverse, &cur.name, cur)?;
            while self.scoped_reverse.step()? {
                out.push((
                    read_dep_node(&self.scoped_reverse, "resolved"),
                    self.scoped_reverse.col_text(6),
                ));
            }
        } else if cur.status == "external_or_missing" && cur.environment_sha256.is_none() {
            self.external_reverse.reset()?;
            self.external_reverse.bind_text(1, &cur.name)?;
            self.external_reverse.bind_opt_text(2, package)?;
            self.external_reverse.bind_opt_text(3, package)?;
            self.external_reverse.bind_opt_text(4, toolchain)?;
            self.external_reverse.bind_opt_text(5, toolchain)?;
            while self.external_reverse.step()? {
                out.push((
                    read_dep_node(&self.external_reverse, "resolved"),
                    self.external_reverse.col_text(6),
                ));
            }
        }
        Ok((out, false))
    }
}

pub(crate) struct PersistCaches<'a> {
    pub local_row_cache: &'a mut HashMap<usize, i64>,
    pub key_row_cache: &'a mut BoundedLru<String, i64>,
    pub nodes_inserted: &'a mut usize,
}

pub(crate) struct IngestStmts<'a> {
    pub ins_node: Stmt<'a>,
    pub sel_node: Stmt<'a>,
    pub ins_decl: Stmt<'a>,
    pub sel_existing_decl: Stmt<'a>,
    pub ins_sig: Stmt<'a>,
    pub ins_dep: Stmt<'a>,
    pub sel_indexed_deps: Stmt<'a>,
    pub del_dep: Stmt<'a>,
    pub repair_record: Stmt<'a>,
    pub adopt_pending: Stmt<'a>,
    pub ins_export: Stmt<'a>,
    pub mark_covered: Stmt<'a>,
}

impl<'a> IngestStmts<'a> {
    pub(crate) fn prepare(db: &'a SqliteDb) -> Result<Self, EngineError> {
        Ok(Self {
            ins_node: db.prepare(
                "INSERT OR IGNORE INTO expr_node(node_key,tag,scalars_json,child_ids_json,child_keys_json,child_pos_json) VALUES(?,?,?,?,?,?)",
            )?,
            sel_node: db.prepare(
                "SELECT id,tag,scalars_json,child_ids_json,child_keys_json,child_pos_json FROM expr_node WHERE node_key=?",
            )?,
            ins_decl: db.prepare(
                "INSERT OR IGNORE INTO declaration(module,name,kind,owner,universe_count,level_params_json,exact_key,type_key,skeleton_key,head_constant,type_root,body_root,record_json,module_build_id,evidence_version,stale,pending_generation) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,1,0,?)",
            )?,
            sel_existing_decl: db.prepare(
                "SELECT id, record_json FROM declaration WHERE module=? AND name=? AND owner=? AND exact_key=? AND COALESCE(module_build_id,0)=? AND evidence_version=1 AND stale=0 AND superseded_by IS NULL LIMIT 1",
            )?,
            ins_sig: db.prepare(
                "INSERT OR IGNORE INTO decl_structural_sig(decl_id,conclusion_head,pi_depth,coercion_depth,stripped_type_key,coercion_stripped_key,basis_hint) VALUES(?,?,?,?,?,?,?)",
            )?,
            ins_dep: db.prepare(
                "INSERT OR IGNORE INTO decl_dep(decl_id,target_name,slot) VALUES(?,?,?)",
            )?,
            sel_indexed_deps: prepare_indexed_deps(db)?,
            del_dep: db.prepare("DELETE FROM decl_dep WHERE decl_id=?")?,
            repair_record: db.prepare("UPDATE declaration SET record_json=? WHERE id=?")?,
            adopt_pending: db.prepare(
                "UPDATE declaration SET pending_generation=?1 WHERE id=?2 AND pending_generation IS NOT NULL AND pending_generation<>?1",
            )?,
            ins_export: db.prepare(
                "INSERT OR IGNORE INTO corpus_declaration_export(decl_id,policy_sha256) VALUES(?,?)",
            )?,
            mark_covered: db.prepare(MARK_COVERED_SQL)?,
        })
    }
}

pub(crate) fn persist_interned_subtree(
    db: &SqliteDb,
    ins_stmt: &mut Stmt<'_>,
    sel_stmt: &mut Stmt<'_>,
    interner: &ExprInterner,
    root_local: usize,
    caches: &mut PersistCaches<'_>,
) -> Result<i64, RefusalOrError> {
    if let Some(&id) = caches.local_row_cache.get(&root_local) {
        return Ok(id);
    }
    let mut stack: Vec<(usize, bool)> = vec![(root_local, false)];
    while let Some((nid, ready)) = stack.pop() {
        if caches.local_row_cache.contains_key(&nid) {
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
                if !caches.local_row_cache.contains_key(&cid) {
                    stack.push((cid, false));
                }
            }
            continue;
        }
        let key = interner.node_key(nid).ok_or_else(|| {
            RefusalOrError::Err(EngineError::new(
                "missing-node",
                format!("key missing for {nid}"),
            ))
        })?;
        if let Some(cached_id) = caches.key_row_cache.get(key) {
            caches.local_row_cache.insert(nid, cached_id);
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
            child_ids.push(*caches.local_row_cache.get(&cid).ok_or_else(|| {
                RefusalOrError::Err(EngineError::new(
                    "corrupt-dag",
                    format!("child {cid} not persisted before parent {nid}"),
                ))
            })?);
        }
        let scalars_json = canonical_json(&json!(scalars)).map_err(RefusalOrError::Err)?;
        let child_ids_json = canonical_json(&json!(child_ids)).map_err(RefusalOrError::Err)?;
        let child_keys_json = canonical_json(&json!(child_keys)).map_err(RefusalOrError::Err)?;
        let child_pos_json = canonical_json(&json!(child_pos)).map_err(RefusalOrError::Err)?;
        ins_stmt.reset().map_err(RefusalOrError::Err)?;
        ins_stmt.bind_text(1, key).map_err(RefusalOrError::Err)?;
        ins_stmt.bind_text(2, tag).map_err(RefusalOrError::Err)?;
        ins_stmt
            .bind_text(3, &scalars_json)
            .map_err(RefusalOrError::Err)?;
        ins_stmt
            .bind_text(4, &child_ids_json)
            .map_err(RefusalOrError::Err)?;
        ins_stmt
            .bind_text(5, &child_keys_json)
            .map_err(RefusalOrError::Err)?;
        ins_stmt
            .bind_text(6, &child_pos_json)
            .map_err(RefusalOrError::Err)?;
        let _ = ins_stmt.step().map_err(RefusalOrError::Err)?;

        let row_id = if db.changes() > 0 {
            *caches.nodes_inserted += 1;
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
        caches.key_row_cache.insert(key.to_owned(), row_id);
        caches.local_row_cache.insert(nid, row_id);
    }
    caches
        .local_row_cache
        .get(&root_local)
        .copied()
        .ok_or_else(|| {
            RefusalOrError::Err(EngineError::new(
                "missing-node",
                format!("root node {root_local} was not persisted"),
            ))
        })
}

struct StoredExprRow {
    node_key: String,
    tag: String,
    scalars: Vec<String>,
    child_ids: Vec<i64>,
    child_keys: Vec<String>,
    child_pos: Vec<usize>,
}

fn load_expr_row(sel: &mut Stmt<'_>, nid: i64) -> Result<StoredExprRow, EngineError> {
    sel.reset()?;
    sel.bind_i64(1, nid)?;
    if !sel.step()? {
        return Err(EngineError::new(
            "missing-node",
            format!("expr_node id {nid} missing"),
        ));
    }
    let node_key = sel.col_text(0);
    let tag = sel.col_text(1);
    let scalars: Vec<String> = serde_json::from_str(&sel.col_text(2))
        .map_err(|e| EngineError::new("corrupt-dag", format!("scalars_json at {nid}: {e}")))?;
    let child_ids: Vec<i64> = serde_json::from_str(&sel.col_text(3))
        .map_err(|e| EngineError::new("corrupt-dag", format!("child_ids_json at {nid}: {e}")))?;
    let child_keys: Vec<String> = serde_json::from_str(&sel.col_text(4))
        .map_err(|e| EngineError::new("corrupt-dag", format!("child_keys_json at {nid}: {e}")))?;
    let child_pos: Vec<usize> = serde_json::from_str(&sel.col_text(5))
        .map_err(|e| EngineError::new("corrupt-dag", format!("child_pos_json at {nid}: {e}")))?;
    sel.reset()?;
    if child_ids.len() != child_keys.len() || child_ids.len() != child_pos.len() {
        return Err(EngineError::new(
            "corrupt-dag",
            format!("child array mismatch at {nid}"),
        ));
    }
    let recomputed = node_content_key(&tag, &scalars, &child_pos, &child_keys)?;
    if recomputed != node_key {
        return Err(EngineError::new(
            "node-key-collision",
            format!("expr_node {nid} stored key {node_key} != recomputed {recomputed}"),
        ));
    }
    Ok(StoredExprRow {
        node_key,
        tag,
        scalars,
        child_ids,
        child_keys,
        child_pos,
    })
}

/// Rebuild the exact exported tree rooted at `expr_node.id = root`
/// (ALEPHIR_REFACTOR_003): explicit post-order stack (constant native stack
/// in the depth), one prepared statement reused for every node, each node
/// loaded and key-checked once (memoized by id), cycles refused. Every
/// parent-to-child edge is still checked: the child's stored key must equal
/// the key the parent recorded, and each node's key is recomputed from its
/// content.
fn resolve_expr_iterative(db: &SqliteDb, root: i64) -> Result<Value, EngineError> {
    let mut sel = db.prepare(
        "SELECT node_key,tag,scalars_json,child_ids_json,child_keys_json,child_pos_json FROM expr_node WHERE id=?",
    )?;
    let mut rows: HashMap<i64, StoredExprRow> = HashMap::new();
    let mut built: HashMap<i64, (String, Value)> = HashMap::new();
    let mut on_path: BTreeSet<i64> = BTreeSet::new();
    let mut stack: Vec<(i64, bool)> = vec![(root, false)];
    while let Some((nid, ready)) = stack.pop() {
        if built.contains_key(&nid) {
            continue;
        }
        if !ready {
            if !on_path.insert(nid) {
                return Err(EngineError::new(
                    "dag-cycle",
                    format!("cycle at expr_node id {nid}"),
                ));
            }
            if !rows.contains_key(&nid) {
                let row = load_expr_row(&mut sel, nid)?;
                rows.insert(nid, row);
            }
            stack.push((nid, true));
            let row = &rows[&nid];
            for &cid in row.child_ids.iter().rev() {
                if on_path.contains(&cid) {
                    return Err(EngineError::new(
                        "dag-cycle",
                        format!("cycle at expr_node id {cid}"),
                    ));
                }
                if !built.contains_key(&cid) {
                    stack.push((cid, false));
                }
            }
            continue;
        }
        let row = rows
            .remove(&nid)
            .ok_or_else(|| EngineError::new("corrupt-dag", format!("row {nid} not loaded")))?;
        let total_len = 1 + row.scalars.len() + row.child_ids.len();
        let mut out = Vec::with_capacity(total_len);
        out.push(Value::String(row.tag.clone()));
        let mut si = row.scalars.iter();
        let mut ci = row.child_ids.iter().zip(row.child_keys.iter());
        for i in 1..total_len {
            if row.child_pos.contains(&i) {
                let (&cid, expected_ck) = ci.next().ok_or_else(|| {
                    EngineError::new("corrupt-dag", format!("missing child slot at {nid}"))
                })?;
                let (actual_ck, child) = built.get(&cid).ok_or_else(|| {
                    EngineError::new(
                        "corrupt-dag",
                        format!("child {cid} not rebuilt before {nid}"),
                    )
                })?;
                if actual_ck != expected_ck {
                    return Err(EngineError::new(
                        "node-key-collision",
                        format!("child {cid} key {actual_ck} != parent expected {expected_ck}"),
                    ));
                }
                out.push(child.clone());
            } else {
                let raw = si.next().ok_or_else(|| {
                    EngineError::new("corrupt-dag", format!("missing scalar slot at {nid}"))
                })?;
                let val: Value = serde_json::from_str(raw).map_err(|e| {
                    EngineError::new("corrupt-dag", format!("scalar JSON at {nid}: {e}"))
                })?;
                out.push(val);
            }
        }
        on_path.remove(&nid);
        built.insert(nid, (row.node_key, Value::Array(out)));
    }
    built
        .remove(&root)
        .map(|(_, v)| v)
        .ok_or_else(|| EngineError::new("missing-node", format!("expr_node id {root} missing")))
}

pub(crate) fn recorded_dep_pairs(rec_json: &str) -> Option<DependencyPairs> {
    record_dep_pairs(&parse_json_bounded(rec_json, MAX_JSON_DEPTH).ok()?)
}

pub(crate) fn prepare_indexed_deps(db: &SqliteDb) -> Result<Stmt<'_>, EngineError> {
    db.prepare("SELECT slot, target_name FROM decl_dep WHERE decl_id=?")
}

pub(crate) fn indexed_dep_pairs(
    st: &mut Stmt<'_>,
    decl_id: i64,
) -> Result<DependencyPairs, EngineError> {
    st.reset()?;
    st.bind_i64(1, decl_id)?;
    let mut pairs = DependencyPairs::new();
    while st.step()? {
        pairs.insert((st.col_text(0), st.col_text(1)));
    }
    Ok(pairs)
}

pub(crate) fn reconcile_deps(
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

fn external_node_info(name: &str, origin: Option<&DepNodeInfo>, ambiguous: bool) -> DepNodeInfo {
    let environment = origin.and_then(|node| node.environment_sha256.clone());
    let status = if ambiguous {
        "ambiguous"
    } else {
        "external_or_missing"
    };
    let prefix = if ambiguous { "ambiguous" } else { "external" };
    let node_id = match (&environment, origin) {
        (Some(env), Some(node)) => format!(
            "{prefix}:{env}@{}::{name}",
            node.checked_toolchain.as_deref().unwrap_or("")
        ),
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

#[cfg(test)]
mod phase03_tests {
    //! ALEPHIR_REFACTOR_003 store regressions that need crate-internal access.
    use super::*;
    use crate::application::corpus_ops::IngestConfig;
    use crate::application::corpus_ops::{backfill_deps_and_sigs, ingest_jsonl};
    use crate::domain::expr::Budget;
    use crate::outcome::MathematicalOutcome;
    use std::io::Cursor;

    fn tmp(tag: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!("aleph_ir_p3_{tag}_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn ingest(db: &Path, text: &str) {
        let out = ingest_jsonl(
            Cursor::new(text.to_owned()),
            &IngestConfig {
                db_path: db.to_path_buf(),
                compiler_identity: "4.35.0".to_owned(),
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
        assert!(matches!(out, MathematicalOutcome::Accepted(_)), "{out:?}");
    }

    fn verdicts(store: &CorpusStore) -> (bool, bool) {
        let flag = match store.check_index_coverage() {
            Ok(_) => true,
            Err(RefusalOrError::Refused(_)) => false,
            Err(RefusalOrError::Err(e)) => panic!("{e:?}"),
        };
        let full = match store.audit_index_coverage_full() {
            Ok(_) => true,
            Err(RefusalOrError::Refused(_)) => false,
            Err(RefusalOrError::Err(e)) => panic!("{e:?}"),
        };
        (flag, full)
    }

    const CORPUS: &str = concat!(
        r#"{"module":"M","name":"M.a","kind":"theorem","type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Dep.A","Dep.B"],"deps_body":[]}"#,
        "\n",
        r#"{"module":"M","name":"M.b","kind":"theorem","type_tree":["c",[null,"Bool"],[]],"body_tree":null,"deps_type":["M.a"],"deps_body":["Dep.C"]}"#,
        "\n",
        r#"{"module":"M","name":"M.c","kind":"def","type_tree":["c",[null,"Int"],[]],"body_tree":null,"deps_type":[],"deps_body":[]}"#,
        "\n"
    );

    /// (a) The flag check and the full `record_json` audit agree through
    /// ingest, every kind of tampering the triggers watch, and backfill.
    #[test]
    fn coverage_flags_agree_with_full_audit() {
        let dir = tmp("cov");
        let db = dir.join("c.sqlite");
        ingest(&db, CORPUS);
        let store = CorpusStore::open(&db).unwrap();
        assert_eq!(verdicts(&store), (true, true));
        let tampers = [
            "DELETE FROM decl_dep WHERE target_name='Dep.B';",
            "INSERT INTO decl_dep(decl_id,target_name,slot) SELECT id,'Extra','type' FROM declaration WHERE name='M.c';",
            "UPDATE decl_dep SET target_name='Other' WHERE target_name='Dep.C';",
            "DELETE FROM decl_structural_sig WHERE decl_id=(SELECT id FROM declaration WHERE name='M.b');",
            "UPDATE declaration SET record_json='{\"module\":\"M\",\"name\":\"M.a\",\"type_tree\":[\"c\",[null,\"Nat\"],[]],\"deps_type\":[\"Dep.A\"],\"deps_body\":[]}' WHERE name='M.a';",
        ];
        for sql in tampers {
            store.exec(sql).unwrap();
            assert_eq!(verdicts(&store), (false, false), "after {sql}");
            drop(store.db().prepare("SELECT 1").unwrap());
            match backfill_deps_and_sigs(&db).unwrap() {
                MathematicalOutcome::Accepted(r) => {
                    assert!(r.index_coverage_complete, "{sql}: {r:?}")
                }
                other => panic!("{other:?}"),
            }
            assert_eq!(verdicts(&store), (true, true), "after backfill of {sql}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// (a) A database written before the flags existed is refused by the
    /// flag check (fail closed) until `backfill`, which sets the flags.
    #[test]
    fn database_without_flags_is_refused_until_backfill() {
        let dir = tmp("noflags");
        let db = dir.join("n.sqlite");
        ingest(&db, CORPUS);
        let store = CorpusStore::open(&db).unwrap();
        store
            .exec("DROP TRIGGER decl_cov_dep_ins; DROP TRIGGER decl_cov_dep_del; DROP TRIGGER decl_cov_dep_upd; DROP TRIGGER decl_cov_sig_del; DROP TRIGGER decl_cov_sig_upd; DROP TRIGGER decl_cov_decl_upd; DROP TRIGGER decl_cov_decl_del; DROP TABLE decl_index_coverage;")
            .unwrap();
        assert_eq!(verdicts(&store), (false, true));
        match backfill_deps_and_sigs(&db).unwrap() {
            MathematicalOutcome::Accepted(r) => {
                assert!(r.index_coverage_complete);
                assert_eq!(
                    r.declarations_scanned, 0,
                    "nothing needed repair, only flags"
                );
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(verdicts(&store), (true, true));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// (a) The coverage check reads no `record_json`: 50k rows whose
    /// records are not JSON pass the flag check, while the full audit
    /// (which parses every record) refuses them.
    #[test]
    fn coverage_check_does_not_parse_record_json() {
        let dir = tmp("noparse");
        let db = dir.join("p.sqlite");
        let store = CorpusStore::open(&db).unwrap();
        assert!(store.init_schema().is_ok());
        store
            .exec(
                "WITH RECURSIVE n(i) AS (SELECT 1 UNION ALL SELECT i+1 FROM n WHERE i<50000) \
                 INSERT INTO declaration(id,module,name,kind,record_json,stale) SELECT i,'M','M.x'||i,'theorem','not json',0 FROM n; \
                 INSERT INTO decl_structural_sig(decl_id,stripped_type_key,coercion_stripped_key) SELECT id,'k','k' FROM declaration; \
                 INSERT INTO decl_index_coverage(decl_id) SELECT id FROM declaration;",
            )
            .unwrap();
        let t0 = std::time::Instant::now();
        let flag = store.check_index_coverage();
        let ms = t0.elapsed().as_millis();
        assert!(matches!(flag, Ok((50_000, 50_000, 0))));
        assert!(matches!(
            store.audit_index_coverage_full(),
            Err(RefusalOrError::Refused(_))
        ));
        eprintln!("p3 coverage_check_does_not_parse_record_json: check_ms={ms}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// (h) A read-only connection refuses writes; the writable one runs
    /// WAL with `synchronous=NORMAL` (1).
    #[test]
    fn readonly_refuses_writes_and_writer_uses_synchronous_normal() {
        let dir = tmp("ro");
        let db = dir.join("r.sqlite");
        ingest(&db, CORPUS);
        let rw = CorpusStore::open(&db).unwrap();
        assert_eq!(rw.scalar_count("PRAGMA synchronous").unwrap(), 1);
        let ro = CorpusStore::open_readonly(&db).unwrap();
        assert_eq!(
            ro.scalar_count("SELECT COUNT(*) FROM declaration").unwrap(),
            3
        );
        let err = ro.db().exec("DELETE FROM declaration;").unwrap_err();
        assert!(err.detail.contains("readonly"), "{err:?}");
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// (c) The key cache evicts the least recently used entry, not all.
    #[test]
    fn bounded_lru_evicts_least_recent_only() {
        let mut lru: BoundedLru<String, i64> = BoundedLru::new(3);
        for (k, v) in [("a", 1), ("b", 2), ("c", 3)] {
            lru.insert(k.to_owned(), v);
        }
        assert_eq!(lru.get("a"), Some(1));
        lru.insert("d".to_owned(), 4);
        assert_eq!(lru.len(), 3);
        assert_eq!(lru.get("b"), None, "b was least recently used");
        assert_eq!(lru.get("a"), Some(1));
        assert_eq!(lru.get("c"), Some(3));
        assert_eq!(lru.get("d"), Some(4));
    }

    /// (g) The transport certificate's canonical key must be the key the
    /// condition index stored (computed with the real universe count); the
    /// former code recomputed it with universes = 0.
    #[test]
    fn transport_certificate_key_matches_indexed_key_for_polymorphic_theorems() {
        let dir = tmp("univ");
        let db = dir.join("u.sqlite");
        let c = |n: &str| json!(["c", [null, n], []]);
        let eq0 = json!(["c", [null, "Eq"], [["0"]]]);
        let left = json!([
            "pi",
            0,
            c("Nat"),
            [
                "pi",
                0,
                c("Bool"),
                ["@", ["@", ["@", eq0, c("Bool")], ["v", 0]], ["v", 0]]
            ]
        ]);
        let right = json!([
            "pi",
            0,
            c("Bool"),
            [
                "pi",
                0,
                c("Nat"),
                ["@", ["@", ["@", eq0, c("Bool")], ["v", 1]], ["v", 1]]
            ]
        ]);
        let text = format!(
            "{}\n{}\n",
            json!({"module":"M","name":"M.l","kind":"theorem","level_params":["u"],"type_tree":left,"body_tree":null,"deps_type":[],"deps_body":[]}),
            json!({"module":"M","name":"M.r","kind":"theorem","level_params":["u"],"type_tree":right,"body_tree":null,"deps_type":[],"deps_body":[]})
        );
        ingest(&db, &text);
        let store = CorpusStore::open(&db).unwrap();
        let report = store.index_conditions(&db).unwrap();
        assert_eq!(report.transport_pairs_inserted, 1);
        let mut st = store
            .db()
            .prepare(
                "SELECT p.evidence, n.normal FROM worker_pair p JOIN worker_normal n ON n.decl_id=p.rhs WHERE p.kind='transport'",
            )
            .unwrap();
        assert!(st.step().unwrap());
        let evidence: Value = serde_json::from_str(&st.col_text(0)).unwrap();
        let indexed_key = st.col_text(1);
        assert_eq!(evidence["status"], "SUPPORTED", "{evidence}");
        assert_eq!(
            evidence["canonical_key"].as_str(),
            Some(indexed_key.as_str())
        );
        assert!(indexed_key.contains("\"pi-unit/v1\",1,"), "{indexed_key}");
        drop(st);
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// SQLite adapter for the domain condition-indexing policy
/// (`domain::conditions::ConditionRepository`, ALEPHIR_REFACTOR_006).
struct SqlConditionRepository<'a> {
    ins_cond: Stmt<'a>,
    ins_norm: Stmt<'a>,
    sel_match: Stmt<'a>,
    ins_pair: Stmt<'a>,
}

impl ConditionRepository for SqlConditionRepository<'_> {
    fn insert_condition(
        &mut self,
        decl_id: i64,
        position: i64,
        role: &str,
        key: &str,
        canonical: &str,
    ) -> Result<(), EngineError> {
        let st = &mut self.ins_cond;
        st.reset()?;
        st.bind_i64(1, decl_id)?;
        st.bind_i64(2, position)?;
        st.bind_text(3, role)?;
        st.bind_text(4, key)?;
        st.bind_text(5, canonical)?;
        let _ = st.step()?;
        Ok(())
    }

    fn insert_normal(
        &mut self,
        decl_id: i64,
        bucket: Option<&str>,
        normal: Option<&str>,
        mapping: &str,
        residual: Option<&str>,
    ) -> Result<(), EngineError> {
        let st = &mut self.ins_norm;
        st.reset()?;
        st.bind_i64(1, decl_id)?;
        match bucket {
            Some(b) => st.bind_text(2, b)?,
            None => st.bind_null(2)?,
        }
        match normal {
            Some(n) => st.bind_text(3, n)?,
            None => st.bind_null(3)?,
        }
        st.bind_text(4, mapping)?;
        match residual {
            Some(r) => st.bind_text(5, r)?,
            None => st.bind_null(5)?,
        }
        let _ = st.step()?;
        Ok(())
    }

    fn earlier_normal_match(
        &mut self,
        bucket: &str,
        normal: &str,
        decl_id: i64,
    ) -> Result<Option<NormalMatch>, EngineError> {
        let st = &mut self.sel_match;
        st.reset()?;
        st.bind_text(1, bucket)?;
        st.bind_text(2, normal)?;
        st.bind_i64(3, decl_id)?;
        st.bind_i64(4, decl_id)?;
        if !st.step()? {
            return Ok(None);
        }
        let other_id = st.col_i64(0);
        let other_uc = st.col_i64(2);
        let Ok(rec) = parse_json_bounded(&st.col_text(1), MAX_JSON_DEPTH) else {
            return Ok(None);
        };
        Ok(stored_type_tree(&rec).map(|type_tree| NormalMatch {
            decl_id: other_id,
            type_tree,
            universe_count: other_uc,
        }))
    }

    fn insert_pair(
        &mut self,
        lhs: i64,
        rhs: i64,
        kind: &str,
        evidence: &str,
    ) -> Result<(), EngineError> {
        let st = &mut self.ins_pair;
        st.reset()?;
        st.bind_i64(1, lhs)?;
        st.bind_i64(2, rhs)?;
        st.bind_text(3, kind)?;
        st.bind_text(4, evidence)?;
        let _ = st.step()?;
        Ok(())
    }
}

/// SQLite adapter for the domain family-analysis policy
/// (`domain::families::FamilyRepository`, ALEPHIR_REFACTOR_006).
struct SqlFamilyRepository<'a> {
    db: &'a SqliteDb,
}

impl SqlFamilyRepository<'_> {
    fn grouped_counts(&self, sql: &str) -> Result<BTreeMap<String, usize>, EngineError> {
        let mut out = BTreeMap::new();
        let mut st = self.db.prepare(sql)?;
        while st.step()? {
            out.insert(st.col_text(0), st.col_i64(1).max(0) as usize);
        }
        Ok(out)
    }
}

impl FamilyRepository for SqlFamilyRepository<'_> {
    fn metric(&mut self, metric: FamilyMetric) -> Result<usize, EngineError> {
        let sql = match metric {
            FamilyMetric::ThmDefCount => "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL AND kind IN ('theorem','def')",
            FamilyMetric::OldHeadConstantNonNull => "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL AND kind IN ('theorem','def') AND head_constant IS NOT NULL AND head_constant != ''",
            FamilyMetric::ConclusionHeadNonNull => "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.kind IN ('theorem','def') AND s.conclusion_head IS NOT NULL AND s.conclusion_head != ''",
            FamilyMetric::WithBody => "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL AND body_root IS NOT NULL",
            FamilyMetric::TheoremWithBody => "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND pending_generation IS NULL AND kind='theorem' AND body_root IS NOT NULL",
            FamilyMetric::TotalDepEdges => "SELECT COUNT(*) FROM decl_dep dd JOIN declaration d ON d.id=dd.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL",
            FamilyMetric::MaxCoercionDepth => "SELECT COALESCE(MAX(s.coercion_depth),0) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL",
        };
        let mut st = self.db.prepare(sql)?;
        Ok(if st.step()? {
            st.col_i64(0).max(0) as usize
        } else {
            0
        })
    }

    fn basis_hint_counts(&mut self) -> Result<BTreeMap<String, usize>, EngineError> {
        self.grouped_counts(
            "SELECT s.basis_hint, COUNT(*) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL GROUP BY s.basis_hint",
        )
    }

    fn coercion_depth_histogram(&mut self) -> Result<BTreeMap<String, usize>, EngineError> {
        // Integer depth rendered as its decimal string key.
        self.grouped_counts(
            "SELECT s.coercion_depth, COUNT(*) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL GROUP BY s.coercion_depth ORDER BY s.coercion_depth ASC",
        )
    }

    fn clusters(
        &mut self,
        key: FamilyKey,
        min_cluster: usize,
        limit: usize,
        classification: &str,
    ) -> Result<Vec<FamilyCluster>, EngineError> {
        let (group_sql, sample_sql) = match key {
            FamilyKey::ExactExpression => (
                "SELECT d.exact_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.body_root IS NOT NULL GROUP BY d.exact_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, d.exact_key LIMIT ?",
                "SELECT d.name,d.id FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.body_root IS NOT NULL AND d.exact_key=? ORDER BY d.name,d.id LIMIT 5",
            ),
            FamilyKey::SharedBody => (
                "SELECT n.node_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d JOIN expr_node n ON n.id=d.body_root WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL GROUP BY n.node_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, n.node_key LIMIT ?",
                "SELECT d.name,d.id FROM declaration d JOIN expr_node n ON n.id=d.body_root WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND n.node_key=? ORDER BY d.name,d.id LIMIT 5",
            ),
            FamilyKey::ExactType => (
                "SELECT d.type_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.kind IN ('theorem','def') GROUP BY d.type_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, d.type_key ASC LIMIT ?",
                "SELECT d.name,d.id FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.kind IN ('theorem','def') AND d.type_key=? ORDER BY d.name,d.id LIMIT 5",
            ),
            FamilyKey::StrippedType => (
                "SELECT s.stripped_type_key, COUNT(*), COUNT(DISTINCT d.module) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.kind IN ('theorem','def') GROUP BY s.stripped_type_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, s.stripped_type_key ASC LIMIT ?",
                "SELECT d.name,d.id FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.kind IN ('theorem','def') AND s.stripped_type_key=? ORDER BY d.name,d.id LIMIT 5",
            ),
            FamilyKey::CoercionStripped => (
                "SELECT s.coercion_stripped_key, COUNT(*), COUNT(DISTINCT d.module) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.kind IN ('theorem','def') GROUP BY s.coercion_stripped_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, s.coercion_stripped_key ASC LIMIT ?",
                "SELECT d.name,d.id FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL AND d.kind IN ('theorem','def') AND s.coercion_stripped_key=? ORDER BY d.name,d.id LIMIT 5",
            ),
        };
        collect_clusters(
            self.db,
            group_sql,
            sample_sql,
            min_cluster,
            limit,
            classification,
        )
    }

    fn top_dep_hubs(&mut self, limit: usize) -> Result<Vec<DepHub>, EngineError> {
        let mut out = Vec::new();
        let mut st = self.db.prepare(
            "SELECT dd.target_name, COUNT(*) FROM decl_dep dd JOIN declaration d ON d.id=dd.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.pending_generation IS NULL GROUP BY dd.target_name ORDER BY COUNT(*) DESC, dd.target_name ASC LIMIT ?",
        )?;
        st.bind_i64(1, limit as i64)?;
        while st.step()? {
            out.push(DepHub {
                target_name: st.col_text(0),
                incoming_edges: st.col_i64(1).max(0) as usize,
            });
        }
        Ok(out)
    }
}
