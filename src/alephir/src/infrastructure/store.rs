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

use crate::domain::expr::{canonical_json, node_content_key, sha256_hex, ExprInterner, StructuralSig};
use crate::domain::generalize::{
    anti_unify, canonical_condition, peel_pi_binders, transport_certificate, AntiUnifyOutcome,
};
use crate::domain::ir_keys::{
    build_scope_parts, record_dep_pairs, BackfillReport, DepHub, DepNodeInfo, DependencyPairs,
    FamilyAnalysisReport, FamilyCluster, QueryFilter, DeclarationSummary,
    CORPUS_CONTRACT_VERSION, SCHEMA_VERSION,
};
use crate::infrastructure::jsonl::parse_json_bounded;
use crate::infrastructure::sqlite_ffi::{SqliteDb, Stmt, TxGuard};
use crate::outcome::{EngineError, RefusalReason};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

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

pub(crate) enum RefusalOrError {
    Refused(RefusalReason),
    Err(EngineError),
}

const KEY_CACHE_LIMIT: usize = 32_768;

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
        let total_active = self
            .scalar_count("SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL")
            .map_err(RefusalOrError::Err)?;
        let indexed_sig = self
            .scalar_count(
                "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL",
            )
            .map_err(RefusalOrError::Err)?;
        let missing_sig = total_active.saturating_sub(indexed_sig);

        let mut indexed_deps = prepare_indexed_deps(&self.db).map_err(RefusalOrError::Err)?;
        let mut dep_mismatch_decls = 0usize;
        {
            let mut st = self
                .db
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

    pub(crate) fn record_snapshot(
        &self,
        snapshot_digest: &str,
        compiler_identity: &str,
        exporter_identity: &str,
        proof_body_policy: &str,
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
        snap.bind_text(5, CORPUS_CONTRACT_VERSION)?;
        snap.bind_text(6, proof_body_policy)?;
        snap.bind_i64(7, seen as i64)?;
        snap.bind_i64(8, inserted as i64)?;
        let _ = snap.step()?;
        Ok(())
    }

    pub(crate) fn resolve_expr(&self, root_id: i64) -> Result<Value, EngineError> {
        let mut stack = BTreeSet::new();
        resolve_expr_inner(&self.db, root_id, &mut stack)
    }

    pub(crate) fn query_declarations(
        &self,
        filter: &QueryFilter,
    ) -> Result<Vec<DeclarationSummary>, EngineError> {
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
                    "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),COALESCE(d.level_params_json,'[]'),d.type_root,d.body_root,COALESCE(d.record_json,'{}'),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.name=? AND d.module=? ORDER BY d.id ASC LIMIT 2",
                )?;
                s.bind_text(1, target_name)?;
                s.bind_text(2, target_mod)?;
                s
            } else {
                let mut s = self.db.prepare(
                    "SELECT d.id,d.module,d.name,COALESCE(d.kind,''),d.owner,COALESCE(d.universe_count,0),COALESCE(d.exact_key,''),COALESCE(d.type_key,''),COALESCE(d.skeleton_key,''),d.head_constant,COALESCE(m.checked_toolchain,''),COALESCE(m.package,''),COALESCE(m.source_sha256,''),COALESCE(d.level_params_json,'[]'),d.type_root,d.body_root,COALESCE(d.record_json,'{}'),m.id,COALESCE(m.import_closure_digest,'') FROM declaration d LEFT JOIN module_build m ON m.id=d.module_build_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.name=? ORDER BY d.id ASC LIMIT 2",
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
        let thm_def_count = self.scalar_count(
            "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND kind IN ('theorem','def')",
        )?;
        let old_head_constant_non_null = self.scalar_count(
            "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND kind IN ('theorem','def') AND head_constant IS NOT NULL AND head_constant != ''",
        )?;
        let conclusion_head_non_null = self.scalar_count(
            "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') AND s.conclusion_head IS NOT NULL AND s.conclusion_head != ''",
        )?;
        let with_body_count = self.scalar_count(
            "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND body_root IS NOT NULL",
        )?;
        let thm_with_body_count = self.scalar_count(
            "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL AND kind='theorem' AND body_root IS NOT NULL",
        )?;
        let total_dep_edges = self.scalar_count(
            "SELECT COUNT(*) FROM decl_dep dd JOIN declaration d ON d.id=dd.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL",
        )?;
        let max_coercion_depth = self.scalar_count(
            "SELECT COALESCE(MAX(s.coercion_depth),0) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL",
        )?;

        let mut basis_hint_counts = BTreeMap::new();
        {
            let mut st = self.db.prepare(
                "SELECT s.basis_hint, COUNT(*) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL GROUP BY s.basis_hint",
            )?;
            while st.step()? {
                basis_hint_counts.insert(st.col_text(0), st.col_i64(1).max(0) as usize);
            }
        }

        let mut coercion_depth_histogram = BTreeMap::new();
        {
            let mut st = self.db.prepare(
                "SELECT s.coercion_depth, COUNT(*) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL GROUP BY s.coercion_depth ORDER BY s.coercion_depth ASC",
            )?;
            while st.step()? {
                coercion_depth_histogram
                    .insert(st.col_i64(0).to_string(), st.col_i64(1).max(0) as usize);
            }
        }

        let exact_expression_clusters = collect_clusters(
            &self.db,
            "SELECT d.exact_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.body_root IS NOT NULL GROUP BY d.exact_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, d.exact_key LIMIT ?",
            "SELECT d.name,d.id FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.body_root IS NOT NULL AND d.exact_key=? ORDER BY d.name,d.id LIMIT 5",
            min_cluster,
            limit,
            "exact-type-and-body-key-lead",
        )?;

        let shared_body_clusters = collect_clusters(
            &self.db,
            "SELECT n.node_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d JOIN expr_node n ON n.id=d.body_root WHERE d.stale=0 AND d.superseded_by IS NULL GROUP BY n.node_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, n.node_key LIMIT ?",
            "SELECT d.name,d.id FROM declaration d JOIN expr_node n ON n.id=d.body_root WHERE d.stale=0 AND d.superseded_by IS NULL AND n.node_key=? ORDER BY d.name,d.id LIMIT 5",
            min_cluster,
            limit,
            "shared-body-dag-root-lead",
        )?;

        let exact_type_clusters = collect_clusters(
            &self.db,
            "SELECT d.type_key, COUNT(*), COUNT(DISTINCT d.module) FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') GROUP BY d.type_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, d.type_key ASC LIMIT ?",
            "SELECT d.name,d.id FROM declaration d WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') AND d.type_key=? ORDER BY d.name,d.id LIMIT 5",
            min_cluster,
            limit,
            "exact-type-key-lead",
        )?;

        let stripped_type_clusters = collect_clusters(
            &self.db,
            "SELECT s.stripped_type_key, COUNT(*), COUNT(DISTINCT d.module) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') GROUP BY s.stripped_type_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, s.stripped_type_key ASC LIMIT ?",
            "SELECT d.name,d.id FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') AND s.stripped_type_key=? ORDER BY d.name,d.id LIMIT 5",
            min_cluster,
            limit,
            "stripped-type-lead",
        )?;

        let coercion_stripped_clusters = collect_clusters(
            &self.db,
            "SELECT s.coercion_stripped_key, COUNT(*), COUNT(DISTINCT d.module) FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') GROUP BY s.coercion_stripped_key HAVING COUNT(*) >= ? ORDER BY COUNT(*) DESC, s.coercion_stripped_key ASC LIMIT ?",
            "SELECT d.name,d.id FROM decl_structural_sig s JOIN declaration d ON d.id=s.decl_id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.kind IN ('theorem','def') AND s.coercion_stripped_key=? ORDER BY d.name,d.id LIMIT 5",
            min_cluster,
            limit,
            "structural-lead-only-not-equivalence",
        )?;

        let mut top_dep_hubs = Vec::new();
        {
            let mut st = self.db.prepare(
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

        Ok(FamilyAnalysisReport {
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
        })
    }

    pub(crate) fn lookup_dep_roots(
        &self,
        name: &str,
        bound_nodes: usize,
        package: Option<&str>,
        toolchain: Option<&str>,
        decl_id: Option<i64>,
    ) -> Result<Result<Vec<DepNodeInfo>, RefusalReason>, EngineError> {
        let active = "d.stale=0 AND d.superseded_by IS NULL";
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
        let active = "d.stale=0 AND d.superseded_by IS NULL";
        let stale = "(d.stale!=0 OR d.superseded_by IS NOT NULL)";
        let declarations = "declaration d LEFT JOIN module_build m ON m.id=d.module_build_id";
        let callers = "decl_dep dd JOIN declaration d ON d.id=dd.decl_id LEFT JOIN module_build m ON m.id=d.module_build_id";

        let fwd = self
            .db
            .prepare("SELECT target_name,slot FROM decl_dep WHERE decl_id=? ORDER BY target_name,slot")?;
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
            "SELECT d.id,s.decl_id IS NULL FROM declaration d LEFT JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL AND d.id>? ORDER BY d.id LIMIT 128",
        )?;
        let mut indexed_deps = prepare_indexed_deps(&self.db)?;
        let mut ins_sig = self.db.prepare(
            "INSERT OR IGNORE INTO decl_structural_sig(decl_id,conclusion_head,pi_depth,coercion_depth,stripped_type_key,coercion_stripped_key,basis_hint) VALUES(?,?,?,?,?,?,?)",
        )?;
        let mut del_dep = self.db.prepare("DELETE FROM decl_dep WHERE decl_id=?")?;
        let mut ins_dep = self.db.prepare(
            "INSERT OR IGNORE INTO decl_dep(decl_id,target_name,slot) VALUES(?,?,?)",
        )?;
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
                let Ok(row) = parse_json_bounded(&record.col_text(0), 2048) else {
                    continue;
                };
                let expected = record_dep_pairs(&row);
                let actual = indexed_dep_pairs(&mut indexed_deps, decl_id)?;
                if needs_sig || expected.as_ref().is_some_and(|deps| deps != &actual) {
                    declarations_scanned += 1;
                }
                if let Some(type_tree) = row.get("type_tree").filter(|_| needs_sig) {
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
                }
            }
            tx.commit()?;
        }

        let _snapshot = self.db.begin_read()?;
        let total_active_decls = self.scalar_count(
            "SELECT COUNT(*) FROM declaration WHERE stale=0 AND superseded_by IS NULL",
        )?;
        let indexed_sig_decls = self.scalar_count(
            "SELECT COUNT(*) FROM declaration d JOIN decl_structural_sig s ON s.decl_id=d.id WHERE d.stale=0 AND d.superseded_by IS NULL",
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

        let mut rows: Vec<(i64, String, i64, String, String)> = Vec::new();
        {
            let mut st = self.db.prepare(
                "SELECT id, COALESCE(kind,''), COALESCE(universe_count,0), COALESCE(skeleton_key,''), COALESCE(record_json,'{}') FROM declaration WHERE stale=0 AND superseded_by IS NULL ORDER BY id ASC",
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

        let mut ins_cond = self.db.prepare(
            "INSERT OR REPLACE INTO worker_condition(decl_id, position, role, key, canonical) VALUES(?,?,?,?,?)",
        )?;
        let mut ins_norm = self.db.prepare(
            "INSERT OR REPLACE INTO worker_normal(decl_id, bucket, normal, mapping, residual) VALUES(?,?,?,?,?)",
        )?;
        let mut sel_match = self.db.prepare(
            "SELECT d.id, d.record_json FROM worker_normal n JOIN declaration d ON d.id=n.decl_id WHERE n.bucket=? AND n.normal=? AND d.id!=? AND d.id<? AND d.stale=0 AND d.superseded_by IS NULL ORDER BY d.id ASC LIMIT 1",
        )?;
        let mut ins_pair = self.db.prepare(
            "INSERT OR REPLACE INTO worker_pair(lhs, rhs, kind, evidence) VALUES(?,?,?,?)",
        )?;

        let mut skeletons: HashMap<(i64, String), (i64, Value)> = HashMap::new();
        let mut transport_pairs: Vec<(i64, i64, Value, Value)> = Vec::new();
        let mut declarations_indexed = 0usize;
        let mut conditions_inserted = 0usize;
        let mut normals_inserted = 0usize;
        let mut lgg_pairs_inserted = 0usize;

        for (decl_id, kind, uc, skel_key, rec_json) in rows {
            let Ok(rec) = parse_json_bounded(&rec_json, 2048) else {
                continue;
            };
            let Some(type_tree) = rec.get("type_tree").cloned() else {
                continue;
            };
            declarations_indexed += 1;
            let (binders, goal) = peel_pi_binders(&type_tree);
            let mut ctx: Vec<Value> = Vec::new();
            let total_pos = binders.len() + 1;
            for pos in 0..total_pos {
                let (role, b_kind, expr): (&str, Value, &Value) = if pos < binders.len() {
                    let (ref bk, ref dom) = binders[pos];
                    let r = if bk.as_i64() == Some(3) {
                        "instance"
                    } else {
                        "domain"
                    };
                    (r, bk.clone(), dom)
                } else {
                    ("conclusion", Value::Null, goal)
                };
                let val = json!(["context/v1", uc, ctx, b_kind, expr]);
                let encoded = canonical_json(&val)?;
                let digest = sha256_hex(encoded.as_bytes());
                ins_cond.reset()?;
                ins_cond.bind_i64(1, decl_id)?;
                ins_cond.bind_i64(2, pos as i64)?;
                ins_cond.bind_text(3, role)?;
                ins_cond.bind_text(4, &digest)?;
                ins_cond.bind_text(5, &encoded)?;
                let _ = ins_cond.step()?;
                conditions_inserted += 1;
                if pos < binders.len() {
                    ctx.push(json!([b_kind, expr]));
                }
            }

            if kind != "theorem" && kind != "thm" {
                continue;
            }
            let u_usize = usize::try_from(uc.max(0)).unwrap_or(0);
            match canonical_condition(&type_tree, u_usize) {
                Ok(cond) => {
                    let bucket = sha256_hex(canonical_json(&Value::String(cond.key.clone()))?.as_bytes());
                    let mapping_json = canonical_json(&json!(cond.mapping))?;
                    sel_match.reset()?;
                    sel_match.bind_text(1, &bucket)?;
                    sel_match.bind_text(2, &cond.key)?;
                    sel_match.bind_i64(3, decl_id)?;
                    sel_match.bind_i64(4, decl_id)?;
                    if sel_match.step()? {
                        let other_id = sel_match.col_i64(0);
                        let other_rec_json = sel_match.col_text(1);
                        if let Ok(other_rec) = parse_json_bounded(&other_rec_json, 2048) {
                            if let Some(other_tree) = other_rec.get("type_tree").cloned() {
                                transport_pairs.push((other_id, decl_id, other_tree, type_tree.clone()));
                            }
                        }
                    }
                    ins_norm.reset()?;
                    ins_norm.bind_i64(1, decl_id)?;
                    ins_norm.bind_text(2, &bucket)?;
                    ins_norm.bind_text(3, &cond.key)?;
                    ins_norm.bind_text(4, &mapping_json)?;
                    ins_norm.bind_null(5)?;
                    let _ = ins_norm.step()?;
                    normals_inserted += 1;
                }
                Err(reason) => {
                    ins_norm.reset()?;
                    ins_norm.bind_i64(1, decl_id)?;
                    ins_norm.bind_null(2)?;
                    ins_norm.bind_null(3)?;
                    ins_norm.bind_text(4, "null")?;
                    ins_norm.bind_text(5, &reason.detail)?;
                    let _ = ins_norm.step()?;
                    normals_inserted += 1;
                }
            }

            let skel_bucket = (uc, skel_key);
            if let Some((first_id, first_tree)) = skeletons.get(&skel_bucket) {
                if *first_id != decl_id {
                    if let AntiUnifyOutcome::Complete(proposal) =
                        anti_unify(first_tree, &type_tree, false, None)?
                    {
                        let ev = serde_json::to_string(&proposal).map_err(|e| {
                            EngineError::new("serialization-error", e.to_string())
                        })?;
                        ins_pair.reset()?;
                        ins_pair.bind_i64(1, *first_id)?;
                        ins_pair.bind_i64(2, decl_id)?;
                        ins_pair.bind_text(3, "LGG")?;
                        ins_pair.bind_text(4, &ev)?;
                        let _ = ins_pair.step()?;
                        lgg_pairs_inserted += 1;
                    }
                }
            } else {
                skeletons.insert(skel_bucket, (decl_id, type_tree));
            }
        }

        let mut transport_pairs_inserted = 0usize;
        for (n, (lhs, rhs, left, right)) in transport_pairs.into_iter().enumerate() {
            let evidence = if n < 12 {
                match transport_certificate(&left, &right) {
                    Ok(cert) => json!({
                        "status": "SUPPORTED",
                        "canonical_key": cert.canonical_key,
                        "source": cert.source,
                    }),
                    Err(reason) => json!({
                        "status": "unsupported",
                        "reason": reason.detail,
                    }),
                }
            } else {
                json!({ "status": "budget" })
            };
            let ev_str = canonical_json(&evidence)?;
            ins_pair.reset()?;
            ins_pair.bind_i64(1, lhs)?;
            ins_pair.bind_i64(2, rhs)?;
            ins_pair.bind_text(3, "transport")?;
            ins_pair.bind_text(4, &ev_str)?;
            let _ = ins_pair.step()?;
            transport_pairs_inserted += 1;
        }
        tx.commit()?;

        Ok(ConditionIndexReport {
            db_path: db_path.to_string_lossy().into_owned(),
            declarations_indexed,
            conditions_inserted,
            normals_inserted,
            lgg_pairs_inserted,
            transport_pairs_inserted,
        })
    }

    pub(crate) fn query_conditions(
        &self,
        kind: &str,
        name: &str,
    ) -> Result<Result<Vec<ConditionQueryHit>, RefusalReason>, EngineError> {
        let active_a = "a.stale=0 AND a.superseded_by IS NULL";
        let active_b = "b.stale=0 AND b.superseded_by IS NULL";
        let active_d = "d.stale=0 AND d.superseded_by IS NULL";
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
                let mut st = self.db.prepare(&format!(
                    "WITH RECURSIVE callers(name) AS (SELECT ? UNION \
                     SELECT d.name FROM declaration d JOIN decl_dep e ON e.decl_id=d.id \
                     JOIN callers c ON c.name=e.target_name WHERE {active_d}) \
                     SELECT d.module, d.name FROM declaration d WHERE {active_d} AND d.name IN callers ORDER BY 1,2"
                ))?;
                st.bind_text(1, name)?;
                while st.step()? {
                    out.push(ConditionQueryHit {
                        module: st.col_text(0),
                        name: st.col_text(1),
                    });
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
    pub key_row_cache: &'a mut HashMap<String, i64>,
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
    pub ins_export: Stmt<'a>,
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
                "INSERT OR IGNORE INTO declaration(module,name,kind,owner,universe_count,level_params_json,exact_key,type_key,skeleton_key,head_constant,type_root,body_root,record_json,module_build_id,evidence_version,stale) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,1,0)",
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
            ins_export: db.prepare(
                "INSERT OR IGNORE INTO corpus_declaration_export(decl_id,policy_sha256) VALUES(?,?)",
            )?,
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
            RefusalOrError::Err(EngineError::new("missing-node", format!("key missing for {nid}")))
        })?;
        if let Some(&cached_id) = caches.key_row_cache.get(key) {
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
        if caches.key_row_cache.len() >= KEY_CACHE_LIMIT {
            caches.key_row_cache.clear();
        }
        caches.key_row_cache.insert(key.to_owned(), row_id);
        caches.local_row_cache.insert(nid, row_id);
    }
    caches.local_row_cache.get(&root_local).copied().ok_or_else(|| {
        RefusalOrError::Err(EngineError::new(
            "missing-node",
            format!("root node {root_local} was not persisted"),
        ))
    })
}

fn resolve_expr_inner(
    db: &SqliteDb,
    nid: i64,
    stack: &mut BTreeSet<i64>,
) -> Result<Value, EngineError> {
    if !stack.insert(nid) {
        return Err(EngineError::new(
            "dag-cycle",
            format!("cycle at expr_node id {nid}"),
        ));
    }
    let (node_key, tag, scalars_json, child_ids_json, child_keys_json, child_pos_json) = {
        let mut sel = db.prepare(
            "SELECT node_key,tag,scalars_json,child_ids_json,child_keys_json,child_pos_json FROM expr_node WHERE id=?",
        )?;
        sel.bind_i64(1, nid)?;
        if !sel.step()? {
            return Err(EngineError::new(
                "missing-node",
                format!("expr_node id {nid} missing"),
            ));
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
    let total_len = 1 + scalars.len() + child_ids.len();
    let mut out = Vec::with_capacity(total_len);
    out.push(Value::String(tag));
    let mut si = scalars.iter();
    let mut ci = child_ids.iter().zip(child_keys.iter());
    for i in 1..total_len {
        if child_pos.contains(&i) {
            let (&cid, expected_ck) = ci.next().ok_or_else(|| {
                EngineError::new("corrupt-dag", format!("missing child slot at {nid}"))
            })?;
            let mut ck_sel = db.prepare("SELECT node_key FROM expr_node WHERE id=?")?;
            ck_sel.bind_i64(1, cid)?;
            if !ck_sel.step()? {
                return Err(EngineError::new(
                    "missing-node",
                    format!("child expr_node {cid} missing"),
                ));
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
            let raw = si.next().ok_or_else(|| {
                EngineError::new("corrupt-dag", format!("missing scalar slot at {nid}"))
            })?;
            let val: Value = serde_json::from_str(raw)
                .map_err(|e| EngineError::new("corrupt-dag", format!("scalar JSON at {nid}: {e}")))?;
            out.push(val);
        }
    }
    stack.remove(&nid);
    Ok(Value::Array(out))
}

pub(crate) fn recorded_dep_pairs(rec_json: &str) -> Option<DependencyPairs> {
    record_dep_pairs(&parse_json_bounded(rec_json, 2048).ok()?)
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
