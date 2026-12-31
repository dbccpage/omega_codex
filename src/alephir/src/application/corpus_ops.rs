//! Corpus ingestion, query, inspection, family analysis, dependency traversal,
//! and backfill orchestration.
//!
//! AuthorityEffect: None.

use crate::domain::expr::{
    canonical_json, compute_structural_sig, sha256_hex, Budget, ExprInterner, InternStop,
    REPRESENTATION_VERSION,
};
use crate::domain::ir_keys::{
    exact_key, head_constant, is_sha256, record_dep_pairs, skeleton_key, type_key, BackfillReport,
    DeclarationDetail, DeclarationSummary, DepEdge, DepNodeInfo, DepQueryReport,
    FamilyAnalysisReport, IngestReport, QueryFilter, BUILD_SCOPE_PREFIX, CORPUS_CONTRACT_VERSION,
};
use crate::infrastructure::jsonl::{
    parse_json_bounded, read_bounded_line, LineRead, MAX_JSON_DEPTH,
};
use crate::infrastructure::sqlite_ffi::TxGuard;
use crate::infrastructure::store::SCHEMA_VERSION;
use crate::infrastructure::store::{
    indexed_dep_pairs, persist_interned_subtree, reconcile_deps, recorded_dep_pairs, BoundedLru,
    CorpusStore, IngestStmts, PersistCaches, RefusalOrError, KEY_CACHE_LIMIT,
};
use crate::outcome::{
    EngineError, EngineResult, MathematicalOutcome, PartialReceipt, RefusalReason,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::io::BufRead;
use std::path::Path;
use std::time::Instant;

const MODULE_CACHE_LIMIT: usize = 32_768;

/// Heap held while one record is parsed and interned, as a multiple of its
/// JSON line length. Measured 2026-12-30 on the Lean 4.35 core export
/// (2.2 GB, 51,559 records): uncapped heap peak 2.62 GB at the 72.6 MB
/// record = 36x; rounded up.
const RECORD_HEAP_FACTOR: u64 = 40;

/// The ingest command (application input; moved from `domain::ir_keys` in
/// ALEPHIR_REFACTOR_006 because it names the database path).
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

/// Stream ExportIR JSONL into SQLite with batched transactions, duplicate handling,
/// bounded per-declaration interning + bounded key cache, prepared-statement reuse,
/// schema compatibility checks, and safe interruption/restart support.
pub fn ingest_jsonl<R: BufRead>(mut reader: R, cfg: &IngestConfig) -> EngineResult<IngestReport> {
    let started = Instant::now();
    let store = CorpusStore::open(&cfg.db_path)?;
    if let Err(stop) = store.init_schema() {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }

    if !cfg.resume {
        let existing = store.scalar_count("SELECT COUNT(*) FROM declaration")?;
        if existing > 0 {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "resume-disabled-existing-corpus".to_owned(),
                detail: format!(
                    "--no-resume given but the database already holds {existing} declarations; use a fresh database or allow resume"
                ),
            }));
        }
    }

    let generation = store.open_generation()?;
    let mut claimed: Vec<i64> = Vec::new();
    let db = store.db();
    let mut stmts = IngestStmts::prepare(db)?;
    let mut key_row_cache: BoundedLru<String, i64> = BoundedLru::new(KEY_CACHE_LIMIT);
    let mut module_cache: BoundedLru<(String, String, String), i64> =
        BoundedLru::new(MODULE_CACHE_LIMIT);
    let mut line_buf: Vec<u8> = Vec::new();
    let mut hasher = Sha256::new();
    let mut input_bytes_read: usize = 0;
    let mut seen: usize = 0;
    let mut contracts: std::collections::BTreeSet<&'static str> = std::collections::BTreeSet::new();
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
    // One spill (commit + drop the caches) is tried before a memory stop.
    let mut spilled = false;

    // Every budget stop first commits the open batch, which holds only
    // declarations whose rows were completely written, so
    // `declarations_processed` is exactly the number of records durably
    // committed by this run; the record being read when the budget hit is
    // never partially written (ALEPHIR_REFACTOR_003). Since review 1872 F3
    // those rows belong to the run's open ingest generation: durable but not
    // published to readers until a later run completes and publishes it
    // ("committed-unpublished").
    macro_rules! budget_stop {
        ($kind:expr, $limit:expr, $visits:expr, $bytes:expr) => {{
            if let Some(guard) = tx.take() {
                guard.commit()?;
            }
            return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                budget_kind: ($kind).to_owned(),
                limit: $limit,
                counted_as: "committed-unpublished".to_owned(),
                declarations_processed: seen,
                total_expr_nodes: $visits,
                unique_dag_nodes: unique_nodes_inserted,
                input_bytes_read: $bytes,
                elapsed_ms: started.elapsed().as_millis() as u64,
            }));
        }};
    }

    loop {
        if let Some(limit_ms) = cfg.budget.max_time_ms {
            if started.elapsed().as_millis() as u64 >= limit_ms {
                budget_stop!("max_time_ms", limit_ms, total_expr_visits, input_bytes_read);
            }
        }
        let read_res =
            read_bounded_line(&mut reader, &mut line_buf, cfg.budget.max_record_bytes)
                .map_err(|e| EngineError::new("io-error", format!("line {}: {e}", line_idx + 1)))?;
        line_idx += 1;
        match read_res {
            LineRead::Eof => break,
            LineRead::TooLong(n) => {
                budget_stop!(
                    "max_record_bytes",
                    cfg.budget.max_record_bytes.unwrap_or(0) as u64,
                    total_expr_visits,
                    input_bytes_read.saturating_add(n)
                );
            }
            LineRead::MemoryCap(partial) => {
                if partial == 0 && !spilled {
                    // Spill: make the open batch durable and drop the
                    // caches, then retry this line once.
                    if let Some(guard) = tx.take() {
                        guard.commit()?;
                        transactions_committed += 1;
                    }
                    tx_count = 0;
                    key_row_cache = BoundedLru::new(KEY_CACHE_LIMIT);
                    module_cache = BoundedLru::new(MODULE_CACHE_LIMIT);
                    crate::infrastructure::memory_cap::release_free_memory();
                    spilled = true;
                    line_idx -= 1;
                    continue;
                }
                budget_stop!(
                    "max_memory",
                    crate::infrastructure::memory_cap::cap_bytes().unwrap_or(0),
                    total_expr_visits,
                    input_bytes_read.saturating_add(partial)
                );
            }
            LineRead::Line(()) => {}
        }
        // Admission for this record: if parsing it would cross the soft
        // line, spill first (commit, drop caches, return freed pages). A
        // single record may then use up to the hard line; if it still
        // cannot fit, stop with everything before it committed (resume
        // after raising the cap).
        let need = (line_buf.len() as u64).saturating_mul(RECORD_HEAP_FACTOR);
        if crate::infrastructure::memory_cap::would_exceed_soft(need) {
            if let Some(guard) = tx.take() {
                guard.commit()?;
                transactions_committed += 1;
            }
            tx_count = 0;
            key_row_cache = BoundedLru::new(KEY_CACHE_LIMIT);
            module_cache = BoundedLru::new(MODULE_CACHE_LIMIT);
            crate::infrastructure::memory_cap::release_free_memory();
            if crate::infrastructure::memory_cap::would_exceed_hard(need) {
                budget_stop!(
                    "max_memory",
                    crate::infrastructure::memory_cap::cap_bytes().unwrap_or(0),
                    total_expr_visits,
                    input_bytes_read.saturating_add(line_buf.len())
                );
            }
        }
        spilled = false;
        input_bytes_read = input_bytes_read.saturating_add(line_buf.len());
        hasher.update(&line_buf);
        if let Some(limit) = cfg.budget.max_input_bytes {
            if input_bytes_read > limit {
                budget_stop!(
                    "max_input_bytes",
                    limit as u64,
                    total_expr_visits,
                    input_bytes_read
                );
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
                budget_stop!(
                    "max_decls",
                    limit as u64,
                    total_expr_visits,
                    input_bytes_read
                );
            }
        }
        let json_limit = cfg
            .budget
            .max_expr_depth
            .map(|d| d.saturating_add(16))
            .unwrap_or(MAX_JSON_DEPTH);
        let row: Value = parse_json_bounded(trimmed, json_limit).map_err(|e| {
            EngineError::new("malformed-json", format!("line {line_idx}: {}", e.detail))
        })?;
        let obj = row.as_object().ok_or_else(|| {
            EngineError::new(
                "malformed-record",
                format!("line {line_idx}: expected JSON object"),
            )
        })?;
        let name = obj.get("name").and_then(Value::as_str).ok_or_else(|| {
            EngineError::new(
                "malformed-record",
                format!("line {line_idx}: missing string 'name'"),
            )
        })?;
        let module = obj.get("module").and_then(Value::as_str).unwrap_or("");
        // export-ir-v2 (ALEPHIR_REFACTOR_002): refuse record versions this
        // engine does not know; a public-stub record is stored as kind
        // "unresolved", never as the "axiom" its stub claims.
        // Same contract as Python `check_record_schema` (shared cases file).
        let schema_version =
            crate::domain::export_record::check_record_schema(obj).map_err(|e| {
                EngineError::new("unsupported-record-schema", format!("line {line_idx}: {e}"))
            })?;
        let kind_status = obj.get("kind_status").and_then(Value::as_str);
        let kind = if schema_version == 2 && kind_status != Some("extracted") {
            "unresolved"
        } else {
            obj.get("kind").and_then(Value::as_str).unwrap_or("unknown")
        };
        let level_params: Vec<String> = obj
            .get("level_params")
            .and_then(Value::as_array)
            .map(|a| {
                a.iter()
                    .filter_map(Value::as_str)
                    .map(str::to_owned)
                    .collect()
            })
            .unwrap_or_default();
        let universe_count = obj
            .get("universe_count")
            .and_then(Value::as_i64)
            .unwrap_or(level_params.len() as i64);
        // shared-dag/v1 (phase 10.1B): intern the node table directly, never
        // expanding it to a tree.
        contracts.insert(match (schema_version, crate::domain::shared_expr::is_shared(obj)) {
            (1, _) => CORPUS_CONTRACT_VERSION,
            (_, false) => "export-ir-v2",
            (_, true) => "export-ir-v2+shared-dag/v1",
        });
        let shared = if crate::domain::shared_expr::is_shared(obj) {
            match crate::domain::shared_expr::SharedView::of(obj) {
                Ok(v) => Some(v),
                Err(e) => {
                    return Err(EngineError::new("malformed-record", format!("line {line_idx}: {}", e.refusal().detail)))
                }
            }
        } else {
            None
        };
        // Statement keys, head and structural signature read the type tree:
        // a shared record's type is expanded (types are small; past the
        // allowance the record is refused, never keyed from nothing). Its
        // exact key streams the body from the table.
        let expanded_type = match &shared {
            Some(v) => match v.expand_value(v.type_root, crate::domain::shared_expr::DEFAULT_TREE_NODES) {
                Ok(t) => Some(t),
                Err(e) => {
                    return Ok(MathematicalOutcome::Refused(crate::outcome::RefusalReason::new(
                        "budget-exceeded",
                        format!("line {line_idx}: type tree: {}", e.refusal().detail),
                    )))
                }
            },
            None => None,
        };
        let type_tree = match &expanded_type {
            Some(t) => t,
            None => obj.get("type_tree").ok_or_else(|| {
                EngineError::new(
                    "malformed-record",
                    format!("line {line_idx}: missing 'type_tree'"),
                )
            })?,
        };
        let body_tree = obj.get("body_tree").filter(|v| !v.is_null());

        if tx.is_none() {
            tx = Some(store.begin_immediate()?);
            tx_count = 0;
        }

        let mut decl_interner = ExprInterner::new();
        let mut local_row_cache: HashMap<usize, i64> = HashMap::new();
        // `--max-nodes` bounds the run, not each declaration: the
        // per-declaration interner gets the remaining allowance. It counts
        // every node of the declaration (also ones already stored), so it is
        // conservative: new rows in this run never exceed the limit.
        let decl_budget = Budget {
            max_nodes: cfg
                .budget
                .max_nodes
                .map(|limit| limit.saturating_sub(unique_nodes_inserted)),
            ..cfg.budget
        };

        let shared_ids = match &shared {
            None => None,
            Some(v) => match v.intern_into(&mut decl_interner, &decl_budget) {
                Ok(ids) => Some(ids),
                Err(InternStop::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
                Err(InternStop::BudgetHit(bk, lim)) => {
                    budget_stop!(
                        bk,
                        lim,
                        total_expr_visits + decl_interner.total_visits(),
                        input_bytes_read
                    );
                }
                Err(InternStop::Error(e)) => return Err(e),
            },
        };
        let tid = match shared_ids.map(|(t, _)| Ok(t)).unwrap_or_else(|| {
            decl_interner.intern_with_budget(type_tree, &decl_budget, Some(&started), 0)
        }) {
            Ok(id) => id,
            Err(InternStop::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
            Err(InternStop::BudgetHit(bk, lim)) => {
                budget_stop!(
                    bk,
                    lim,
                    total_expr_visits + decl_interner.total_visits(),
                    input_bytes_read
                );
            }
            Err(InternStop::Error(e)) => return Err(e),
        };
        let bid = if let Some((_, b)) = shared_ids {
            b
        } else if let Some(bt) = body_tree {
            match decl_interner.intern_with_budget(bt, &decl_budget, Some(&started), 0) {
                Ok(id) => Some(id),
                Err(InternStop::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
                Err(InternStop::BudgetHit(bk, lim)) => {
                    budget_stop!(
                        bk,
                        lim,
                        total_expr_visits + decl_interner.total_visits(),
                        input_bytes_read
                    );
                }
                Err(InternStop::Error(e)) => return Err(e),
            }
        } else {
            None
        };
        total_expr_visits += decl_interner.total_visits();

        let type_root = {
            let mut caches = PersistCaches {
                local_row_cache: &mut local_row_cache,
                key_row_cache: &mut key_row_cache,
                nodes_inserted: &mut unique_nodes_inserted,
            };
            match persist_interned_subtree(
                db,
                &mut stmts.ins_node,
                &mut stmts.sel_node,
                &decl_interner,
                tid,
                &mut caches,
            ) {
                Ok(id) => id,
                Err(RefusalOrError::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
                Err(RefusalOrError::Err(e)) => return Err(e),
            }
        };
        let body_root = match bid {
            Some(b) => {
                let mut caches = PersistCaches {
                    local_row_cache: &mut local_row_cache,
                    key_row_cache: &mut key_row_cache,
                    nodes_inserted: &mut unique_nodes_inserted,
                };
                match persist_interned_subtree(
                    db,
                    &mut stmts.ins_node,
                    &mut stmts.sel_node,
                    &decl_interner,
                    b,
                    &mut caches,
                ) {
                    Ok(id) => Some(id),
                    Err(RefusalOrError::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
                    Err(RefusalOrError::Err(e)) => return Err(e),
                }
            }
            None => None,
        };

        let (source_sha, build_scope, export_policy) = match obj.get("build_provenance") {
            None => (cfg.source_sha256.as_str(), String::new(), None),
            Some(v) => {
                let source = v
                    .get("source_sha256")
                    .and_then(Value::as_str)
                    .filter(|s| is_sha256(s));
                let environment = v
                    .get("environment_sha256")
                    .and_then(Value::as_str)
                    .filter(|s| is_sha256(s));
                let artifact = v
                    .get("artifact_sha256")
                    .and_then(Value::as_str)
                    .filter(|s| is_sha256(s));
                let (Some(source), Some(environment), Some(artifact)) =
                    (source, environment, artifact)
                else {
                    return Err(EngineError::new(
                        "malformed-record",
                        format!("line {line_idx}: incomplete build provenance"),
                    ));
                };
                let policy = v
                    .get("export_policy_sha256")
                    .map(|value| {
                        value.as_str().filter(|s| is_sha256(s)).ok_or_else(|| {
                            EngineError::new(
                                "malformed-record",
                                format!("line {line_idx}: invalid export policy digest"),
                            )
                        })
                    })
                    .transpose()?;
                (
                    source,
                    format!("{BUILD_SCOPE_PREFIX}{environment}:{artifact}"),
                    policy,
                )
            }
        };
        let module_key = (module.to_owned(), source_sha.to_owned(), build_scope);
        let mod_build_id = if let Some(mid) = module_cache.get(&module_key) {
            mid
        } else {
            let mid = store.ensure_module_build(
                module,
                &cfg.package,
                source_sha,
                &cfg.compiler_identity,
                &module_key.2,
            )?;
            module_cache.insert(module_key, mid);
            mid
        };

        let ek = match &shared {
            Some(v) => {
                let limit = cfg.budget.max_time_ms;
                let expired = || limit.is_some_and(|l| started.elapsed().as_millis() as u64 >= l);
                match v.exact_key_until(universe_count, &expired) {
                    Ok(k) => k,
                    Err(crate::domain::shared_expr::SharedError::Deadline) => {
                        budget_stop!("max_time_ms", limit.unwrap_or(0), total_expr_visits, input_bytes_read);
                    }
                    Err(e) => return Err(e.engine()),
                }
            }
            None => exact_key(universe_count, type_tree, body_tree)?,
        };
        let tk = type_key(universe_count, type_tree)?;
        let sk = skeleton_key(universe_count, type_tree)?;
        let hc = head_constant(type_tree);
        let lp_json = canonical_json(&json!(level_params))?;
        let rec_json = canonical_json(&row)?;

        stmts.ins_decl.reset()?;
        stmts.ins_decl.bind_text(1, module)?;
        stmts.ins_decl.bind_text(2, name)?;
        stmts.ins_decl.bind_text(3, kind)?;
        stmts.ins_decl.bind_text(4, &cfg.owner)?;
        stmts.ins_decl.bind_i64(5, universe_count)?;
        stmts.ins_decl.bind_text(6, &lp_json)?;
        stmts.ins_decl.bind_text(7, &ek)?;
        stmts.ins_decl.bind_text(8, &tk)?;
        stmts.ins_decl.bind_text(9, &sk)?;
        stmts.ins_decl.bind_opt_text(10, hc.as_deref())?;
        stmts.ins_decl.bind_i64(11, type_root)?;
        stmts.ins_decl.bind_opt_i64(12, body_root)?;
        stmts.ins_decl.bind_text(13, &rec_json)?;
        stmts.ins_decl.bind_i64(14, mod_build_id)?;
        stmts.ins_decl.bind_i64(15, generation)?;
        let _ = stmts.ins_decl.step()?;
        let mut deps = record_dep_pairs(&row);
        let decl_id_opt = if db.changes() > 0 {
            inserted += 1;
            let id = db.last_insert_rowid();
            claimed.push(id);
            Some(id)
        } else {
            duplicates += 1;
            stmts.sel_existing_decl.reset()?;
            stmts.sel_existing_decl.bind_text(1, module)?;
            stmts.sel_existing_decl.bind_text(2, name)?;
            stmts.sel_existing_decl.bind_text(3, &cfg.owner)?;
            stmts.sel_existing_decl.bind_text(4, &ek)?;
            stmts.sel_existing_decl.bind_i64(5, mod_build_id)?;
            if stmts.sel_existing_decl.step()? {
                let id = stmts.sel_existing_decl.col_i64(0);
                let previous_deps = recorded_dep_pairs(&stmts.sel_existing_decl.col_text(1));
                stmts.sel_existing_decl.reset()?;
                // a row left unpublished by another generation joins
                // this one, so it is published only if this run completes
                stmts.adopt_pending.reset()?;
                stmts.adopt_pending.bind_i64(1, generation)?;
                stmts.adopt_pending.bind_i64(2, id)?;
                let _ = stmts.adopt_pending.step()?;
                if db.changes() > 0 {
                    claimed.push(id);
                }
                if let Some(previous_deps) = previous_deps {
                    if deps
                        .as_ref()
                        .is_some_and(|incoming| incoming != &previous_deps)
                    {
                        return Err(EngineError::new(
                            "conflicting-dependency-record",
                            format!(
                                "line {line_idx}: dependency record changed for {module}::{name}"
                            ),
                        ));
                    }
                    deps = Some(previous_deps);
                } else if deps.is_some() {
                    stmts.repair_record.reset()?;
                    stmts.repair_record.bind_text(1, &rec_json)?;
                    stmts.repair_record.bind_i64(2, id)?;
                    let _ = stmts.repair_record.step()?;
                }
                Some(id)
            } else {
                None
            }
        };
        if let Some(decl_id) = decl_id_opt {
            if let Some(policy) = export_policy {
                stmts.ins_export.reset()?;
                stmts.ins_export.bind_i64(1, decl_id)?;
                stmts.ins_export.bind_text(2, policy)?;
                let _ = stmts.ins_export.step()?;
            }
            let sig = compute_structural_sig(type_tree)?;
            stmts.ins_sig.reset()?;
            stmts.ins_sig.bind_i64(1, decl_id)?;
            stmts
                .ins_sig
                .bind_opt_text(2, sig.conclusion_head.as_deref())?;
            stmts.ins_sig.bind_i64(3, sig.pi_depth as i64)?;
            stmts.ins_sig.bind_i64(4, sig.coercion_depth as i64)?;
            stmts.ins_sig.bind_text(5, &sig.stripped_type_key)?;
            stmts.ins_sig.bind_text(6, &sig.coercion_stripped_key)?;
            stmts.ins_sig.bind_text(7, &sig.basis_hint)?;
            let _ = stmts.ins_sig.step()?;
            if db.changes() > 0 {
                sigs_inserted += 1;
            }
            if let Some(deps) = deps {
                let actual = indexed_dep_pairs(&mut stmts.sel_indexed_deps, decl_id)?;
                deps_inserted += reconcile_deps(
                    db,
                    &mut stmts.ins_dep,
                    &mut stmts.del_dep,
                    decl_id,
                    &actual,
                    &deps,
                )?;
                stmts.mark_covered.reset()?;
                stmts.mark_covered.bind_i64(1, decl_id)?;
                let _ = stmts.mark_covered.step()?;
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
    // Phase 10.1F: the contract recorded is the one of the records read, not
    // a constant (v2 exports were labelled export-ir-v1).
    let contract = contracts.iter().cloned().collect::<Vec<_>>().join(",");
    drop(stmts);
    store.publish_generation(
        generation,
        &claimed,
        &snapshot_digest,
        &cfg.compiler_identity,
        &cfg.exporter_identity,
        &cfg.proof_body_policy,
        &contract,
        seen,
        inserted,
    )?;

    Ok(MathematicalOutcome::Accepted(IngestReport {
        db_path: cfg.db_path.to_string_lossy().into_owned(),
        schema_version: SCHEMA_VERSION,
        representation_version: REPRESENTATION_VERSION.to_owned(),
        corpus_contract_version: contract,
        snapshot_digest,
        compiler_identity: cfg.compiler_identity.clone(),
        compiler_identity_status: if cfg.compiler_identity.trim().is_empty() { "not-given: pass --compiler; nothing in the records names the toolchain" } else { "given by --compiler" }.to_owned(),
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

/// Exact bounded retrieval over active declarations with full provenance.
pub fn query_declarations(
    db_path: &Path,
    filter: &QueryFilter,
) -> EngineResult<Vec<DeclarationSummary>> {
    let store = CorpusStore::open_readonly(db_path)?;
    Ok(MathematicalOutcome::Accepted(
        store.query_declarations(filter)?,
    ))
}

/// Inspect one declaration by ID or qualified name (optionally scoped by module),
/// verifying exact DAG round-trip reconstruction against stored content keys.
pub fn inspect_declaration(
    db_path: &Path,
    id: Option<i64>,
    name: Option<&str>,
    module: Option<&str>,
) -> EngineResult<DeclarationDetail> {
    let store = CorpusStore::open_readonly(db_path)?;
    let row = match store.find_declaration_row(id, name, module)? {
        Ok(Some(row)) => row,
        Ok(None) => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "not-found".to_owned(),
                detail: "no matching declaration found".to_owned(),
            }));
        }
        Err(refusal) => return Ok(MathematicalOutcome::Refused(refusal)),
    };

    let type_tree = match row.type_root {
        Some(tid) => store.resolve_expr(tid)?,
        None => Value::Null,
    };
    let body_tree = match row.body_root {
        Some(bid) => Some(store.resolve_expr(bid)?),
        None => None,
    };
    let recomputed_exact = exact_key(row.summary.universe_count, &type_tree, body_tree.as_ref())?;
    let verified_round_trip = recomputed_exact == row.summary.exact_key;

    Ok(MathematicalOutcome::Accepted(DeclarationDetail {
        summary: row.summary,
        level_params: row.level_params,
        type_tree,
        body_tree,
        record_json: row.record_json,
        verified_round_trip,
    }))
}

/// Analyze structural clusters, `pi`-peeled head coverage, coercion depth, and dependency hubs.
pub fn analyze_families(
    db_path: &Path,
    min_cluster: usize,
    limit: usize,
) -> EngineResult<FamilyAnalysisReport> {
    let store = CorpusStore::open_readonly(db_path)?;
    if let Err(stop) = store.check_existing_schema() {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }
    let _snapshot = store.begin_read()?;
    let (total_active_decls, indexed_sig_decls, missing_sig_decls) =
        match store.check_index_coverage() {
            Ok(v) => v,
            Err(RefusalOrError::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
            Err(RefusalOrError::Err(e)) => return Err(e),
        };
    let report = store.analyze_families_report(
        db_path,
        min_cluster,
        limit,
        total_active_decls,
        indexed_sig_decls,
        missing_sig_decls,
    )?;
    Ok(MathematicalOutcome::Accepted(report))
}

/// Bounded forward or reverse dependency traversal over `decl_dep`.
pub fn query_deps(
    db_path: &Path,
    name: &str,
    direction: &str,
    max_depth: usize,
    max_nodes: usize,
) -> EngineResult<DepQueryReport> {
    query_deps_scoped(
        db_path, name, direction, max_depth, max_nodes, None, None, None,
    )
}

struct DepGraphState {
    visited: BTreeMap<String, DepNodeInfo>,
    frontier: VecDeque<(DepNodeInfo, usize)>,
    edges: Vec<DepEdge>,
    truncated: bool,
    boundary_edges_omitted: usize,
}

fn admit_edge(
    direction: &str,
    bound_nodes: usize,
    state: &mut DepGraphState,
    cur: &DepNodeInfo,
    neighbor: DepNodeInfo,
    slot: String,
    depth: usize,
) {
    let neighbor_status = neighbor.status.clone();
    if !state.visited.contains_key(&neighbor.node_id) {
        if state.visited.len() >= bound_nodes {
            state.truncated = true;
            state.boundary_edges_omitted += 1;
            return;
        }
        state
            .visited
            .insert(neighbor.node_id.clone(), neighbor.clone());
        state.frontier.push_back((neighbor.clone(), depth + 1));
    }
    let (from_name, to_name) = if direction == "forward" {
        (cur.node_id.clone(), neighbor.node_id)
    } else {
        (neighbor.node_id, cur.node_id.clone())
    };
    let binding_status = if direction == "forward" {
        state
            .visited
            .get(&to_name)
            .map(|n| n.status.as_str())
            .unwrap_or(neighbor_status.as_str())
    } else {
        cur.status.as_str()
    };
    let binding = match binding_status {
        "resolved" => "unverified_name_match",
        "stale" => "stale_candidate",
        "ambiguous" => "ambiguous",
        _ => "unresolved",
    };
    state.edges.push(DepEdge {
        from_name,
        to_name,
        slot,
        binding: binding.to_owned(),
    });
}

/// Bounded environment-qualified forward or reverse dependency traversal over `decl_dep`.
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
    let store = CorpusStore::open_readonly(db_path)?;
    if let Err(stop) = store.check_existing_schema() {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }
    let _snapshot = store.begin_read()?;
    let (total_active_decls, indexed_sig_decls, missing_sig_decls) =
        match store.check_index_coverage() {
            Ok(v) => v,
            Err(RefusalOrError::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
            Err(RefusalOrError::Err(e)) => return Err(e),
        };

    let bound_nodes = max_nodes.clamp(1, 50_000);
    let roots = match store.lookup_dep_roots(name, bound_nodes, package, toolchain, decl_id)? {
        Ok(r) => r,
        Err(refusal) => return Ok(MathematicalOutcome::Refused(refusal)),
    };

    let mut state = DepGraphState {
        visited: BTreeMap::new(),
        frontier: VecDeque::new(),
        edges: Vec::new(),
        truncated: false,
        boundary_edges_omitted: 0,
    };
    for root in roots {
        if state.visited.len() >= bound_nodes {
            state.truncated = true;
            break;
        }
        state.visited.insert(root.node_id.clone(), root.clone());
        state.frontier.push_back((root, 0));
    }

    let mut cursor = store.prepare_dep_cursor()?;
    let mut ambiguous_reverse_lookups = 0;

    while let Some((cur, depth)) = state.frontier.pop_front() {
        if depth >= max_depth {
            continue;
        }
        if direction == "forward" {
            for (neighbor, slot) in cursor.forward_neighbors(&cur)? {
                admit_edge(
                    direction,
                    bound_nodes,
                    &mut state,
                    &cur,
                    neighbor,
                    slot,
                    depth,
                );
            }
        } else {
            let (neighbors, ambiguous) = cursor.reverse_neighbors(&cur, package, toolchain)?;
            if ambiguous {
                ambiguous_reverse_lookups += 1;
                continue;
            }
            for (neighbor, slot) in neighbors {
                admit_edge(
                    direction,
                    bound_nodes,
                    &mut state,
                    &cur,
                    neighbor,
                    slot,
                    depth,
                );
            }
        }
    }

    let mut nodes: Vec<String> = Vec::with_capacity(state.visited.len());
    let mut node_details: Vec<DepNodeInfo> = Vec::with_capacity(state.visited.len());
    let mut node_statuses: BTreeMap<String, String> = BTreeMap::new();
    let mut status_counts: BTreeMap<String, usize> = BTreeMap::new();
    for (nid, info) in state.visited {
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
        boundary_edges_omitted: state.boundary_edges_omitted,
        ambiguous_reverse_lookups,
        nodes,
        node_details,
        node_statuses,
        status_counts,
        edges: state.edges,
        truncated: state.truncated,
    }))
}

/// Idempotently ensure `decl_dep` and `decl_structural_sig` tables exist on a
/// `user_version = 5` (`SCHEMA_VERSION`) database and backfill missing signatures and dependency sets.
pub fn backfill_deps_and_sigs(db_path: &Path) -> EngineResult<BackfillReport> {
    let store = CorpusStore::open(db_path)?;
    if let Err(stop) = store.init_schema() {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }
    let report = store.backfill_all(db_path, compute_structural_sig)?;
    Ok(MathematicalOutcome::Accepted(report))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain::expr::Budget;
    use crate::infrastructure::store::SCHEMA_SQL;
    use std::io::Cursor;

    #[test]
    fn ingest_query_inspect_and_restart_idempotence() {
        let dir = std::env::temp_dir().join(format!("aleph_ir_store_test_{}", std::process::id()));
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

    /// Phase 10.1 regression witness: a shared record gets the same exact,
    /// type and skeleton keys, head constant and structural signature as the
    /// tree record of the same declaration (before the fix every shared
    /// record was keyed from a null type tree).
    #[test]
    fn shared_and_tree_records_get_the_same_keys() {
        use crate::domain::shared_expr::SharedView;
        let nm = |s: &str| json!([null, s]);
        let shared: Value = json!({"name": "M.k", "module": "M", "kind": "def", "level_params": ["u"], "safety": "safe",
            "schema": "export-ir-v2", "schema_version": 2, "expr_encoding": "shared-dag/v1",
            "expr_nodes": [["c", nm("Nat"), []], ["c", nm("Eq"), [["u", 0]]], ["v", 0], ["@", 1, 2],
                           ["pi", 0, 0, 3, "x"], ["lam", 0, 0, 2, "x"]],
            "type_root": 4, "body_root": 5, "type_tree": null, "body_tree": null,
            "body_status": "extracted", "extra": {}, "kind_status": "extracted", "deps_value_status": "complete",
            "is_private_name": false, "is_unsafe": false, "type_binders": [["x", 0]], "body_binders": [["x", 0]],
            "deps_type": ["Eq", "Nat"], "deps_body": [], "deps_value": [], "deps_rules": [], "deps_direct": ["Eq", "Nat"],
            "mutual_group": ["M.k"], "reducibility_hints": {"kind": "opaque"}, "attributes": {}, "tree_stats": {},
            "decl_range": {"start_line": 1, "end_line": 1, "start_col": 0, "end_col": 1},
            "source_file": "/p/.lake/build/lib/lean/M.olean"});
        let mut shared = shared;
        shared["axiom_census"] = json!({"direct_axiom_deps": [], "direct_axiom_deps_status": "complete",
                "direct_syntactic_deps": ["Eq", "Nat"], "direct_syntactic_deps_status": "complete",
                "missing_direct_deps": [], "missing_transitive_constants": [], "transitive_axioms": [],
                "transitive_method": "test", "transitive_status": "collected"});
        let o = shared.as_object().unwrap();
        let v = SharedView::of(o).unwrap();
        let mut tree = o.clone();
        for k in ["expr_encoding", "expr_nodes", "type_root", "body_root"] {
            tree.remove(k);
        }
        tree.insert("type_tree".into(), v.expand_value(4, 100).unwrap());
        tree.insert("body_tree".into(), v.expand_value(5, 100).unwrap());
        let mut keys = Vec::new();
        for (tag, line) in [("tree", Value::Object(tree)), ("shared", shared.clone())] {
            let dir = std::env::temp_dir().join(format!("aleph_ir_shared_keys_{tag}_{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let db_path = dir.join("c.sqlite");
            let out = ingest_jsonl(
                Cursor::new(line.to_string() + "\n"),
                &IngestConfig {
                    db_path: db_path.clone(),
                    compiler_identity: String::new(),
                    exporter_identity: "ExportIR".to_owned(),
                    proof_body_policy: "omitted".to_owned(),
                    package: "aleph".to_owned(),
                    source_sha256: String::new(),
                    owner: String::new(),
                    batch_size: 10,
                    resume: false,
                    budget: Budget::unbounded(),
                },
            )
            .unwrap();
            assert!(matches!(out, MathematicalOutcome::Accepted(_)), "{tag}: {out:?}");
            let row = match inspect_declaration(&db_path, None, Some("M.k"), Some("M")).unwrap() {
                MathematicalOutcome::Accepted(d) => {
                    assert!(d.verified_round_trip, "{tag}: round trip");
                    let m = d.summary;
                    (m.exact_key, m.type_key, m.skeleton_key, m.head_constant)
                }
                other => panic!("{tag}: {other:?}"),
            };
            keys.push(row);
            let _ = std::fs::remove_dir_all(&dir);
        }
        assert_eq!(keys[0], keys[1]);
        assert_eq!(keys[0].3, None, "a pi type has no head constant");
        assert_eq!(keys[0].0, crate::domain::ir_keys::exact_key(1, &v.expand_value(4, 100).unwrap(), Some(&v.expand_value(5, 100).unwrap())).unwrap());
    }

    #[test]
    fn export_ir_v2_stub_is_unresolved_and_unknown_version_refused() {
        let dir = std::env::temp_dir().join(format!("aleph_ir_v2_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("corpus.sqlite");
        let cfg = |db: &std::path::Path| IngestConfig {
            db_path: db.to_path_buf(),
            compiler_identity: "Lean 4.35.0".to_owned(),
            exporter_identity: "aleph-export-ir".to_owned(),
            proof_body_policy: "omitted".to_owned(),
            package: "aleph".to_owned(),
            source_sha256: "abc".to_owned(),
            owner: String::new(),
            batch_size: 8,
            resume: true,
            budget: Budget::unbounded(),
        };
        // Full v2 records from the shared contract fixture (F05).
        let doc: Value = serde_json::from_str(include_str!(
            "../../../../omega_engine/alephir/tests/fixtures/export_ir_v2/schema_contract_cases.json"
        )).unwrap();
        let mut stub = doc["bases"]["stub"].clone();
        stub["module"] = json!("M");
        stub["name"] = json!("M.pubThm");
        let mut real_ax = stub.clone();
        real_ax["name"] = json!("M.realAx");
        real_ax["kind_status"] = json!("extracted");
        real_ax["body_status"] = json!("not-applicable");
        real_ax["deps_value_status"] = json!("not-applicable");
        let corpus = format!("{stub}\n{real_ax}\n");
        let out = ingest_jsonl(Cursor::new(corpus), &cfg(&db_path)).expect("no engine error");
        // phase 10.1F: v2 records are recorded as export-ir-v2, not export-ir-v1
        match &out {
            MathematicalOutcome::Accepted(r) => {
                assert_eq!(r.corpus_contract_version, "export-ir-v2");
                assert_eq!(r.compiler_identity_status, "given by --compiler");
            }
            other => panic!("{other:?}"),
        }
        let kind_hits = |kind: &str| match query_declarations(
            &db_path,
            &QueryFilter {
                name: None,
                module: Some("M".to_owned()),
                contains: None,
                exact_key: None,
                type_key: None,
                kind: Some(kind.to_owned()),
                limit: 10,
            },
        )
        .expect("no engine error")
        {
            MathematicalOutcome::Accepted(h) => h.into_iter().map(|h| h.name).collect::<Vec<_>>(),
            other => panic!("expected hits, got {other:?}"),
        };
        assert_eq!(kind_hits("unresolved"), vec!["M.pubThm".to_owned()]);
        assert_eq!(kind_hits("axiom"), vec!["M.realAx".to_owned()]);

        let mut future = real_ax.clone();
        future["schema_version"] = json!(3);
        let future = future.to_string();
        let err = ingest_jsonl(Cursor::new(future), &cfg(&db_path)).expect_err("v3 refused");
        assert_eq!(err.code, "unsupported-record-schema");
        let mut odd = real_ax.clone();
        odd["kind_status"] = json!("guessed");
        let odd = odd.to_string();
        let err = ingest_jsonl(Cursor::new(odd), &cfg(&db_path))
            .expect_err("unknown kind_status refused");
        assert_eq!(err.code, "unsupported-record-schema");
        let mut unversioned = real_ax.clone();
        unversioned
            .as_object_mut()
            .unwrap()
            .remove("schema_version");
        let err = ingest_jsonl(Cursor::new(unversioned.to_string()), &cfg(&db_path))
            .expect_err("v2-shaped record without schema_version refused, not defaulted to v1");
        assert_eq!(err.code, "unsupported-record-schema");
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn incompatible_schema_version_is_refused() {
        let dir = std::env::temp_dir().join(format!("aleph_ir_bad_schema_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("old.sqlite");
        {
            let store = CorpusStore::open(&db_path).unwrap();
            store
                .exec("CREATE TABLE declaration(id INTEGER PRIMARY KEY); PRAGMA user_version=2;")
                .unwrap();
        }
        let line =
            r#"{"module":"M","name":"x","kind":"def","type_tree":["sort",["0"]],"body_tree":null}"#;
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
        let dir =
            std::env::temp_dir().join(format!("aleph_ir_families_test_{}", std::process::id()));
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
                assert!(d
                    .node_details
                    .iter()
                    .any(|n| n.name == "M.Mul.op_eq" && n.status == "resolved"));
                assert!(d
                    .node_details
                    .iter()
                    .any(|n| n.name == "Eq" && n.status == "external_or_missing"));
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
        let dir =
            std::env::temp_dir().join(format!("aleph_ir_backfill_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("legacy_v4.sqlite");
        let rec = r#"{"module":"M","name":"M.thm","kind":"theorem","level_params":[],"type_tree":["pi",0,["sort",["0"]],["c",[null,"Eq"],[]]],"body_tree":null,"deps_type":["Eq","MissingExt"],"deps_body":[]}"#;
        {
            let store = CorpusStore::open(&db_path).unwrap();
            store.exec(SCHEMA_SQL).unwrap();
            store
                .exec("DROP TABLE decl_dep; DROP TABLE decl_structural_sig; PRAGMA user_version=5;")
                .unwrap();
            let mut ins = store
                .db()
                .prepare(
                    "INSERT INTO declaration(module,name,kind,owner,universe_count,exact_key,type_key,skeleton_key,record_json,stale) VALUES('M','M.thm','theorem','',0,'e','t','s',?,0)",
                )
                .unwrap();
            ins.bind_text(1, rec).unwrap();
            let _ = ins.step().unwrap();
        }

        let first = backfill_deps_and_sigs(&db_path).expect("no engine error");
        match first {
            MathematicalOutcome::Accepted(r) => {
                assert_eq!(r.schema_version, 5);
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
        let dir =
            std::env::temp_dir().join(format!("aleph_ir_dep_status_test_{}", std::process::id()));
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
            let store = CorpusStore::open(&db_path).unwrap();
            store
                .exec("UPDATE declaration SET stale=1 WHERE name='M.stale';")
                .unwrap();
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r01_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let db_path = dir.join("missing_tables.sqlite");
        let rec = r#"{"module":"M","name":"M.a","kind":"theorem","level_params":[],"type_tree":["c",[null,"Nat"],[]],"body_tree":null,"deps_type":["Nat"],"deps_body":[]}"#;
        {
            let store = CorpusStore::open(&db_path).unwrap();
            store.exec(SCHEMA_SQL).unwrap();
            store
                .exec("DROP TABLE decl_dep; DROP TABLE decl_structural_sig; PRAGMA user_version=5;")
                .unwrap();
            let mut ins = store
                .db()
                .prepare(
                    "INSERT INTO declaration(module,name,kind,owner,universe_count,exact_key,type_key,skeleton_key,record_json,stale) VALUES('M','M.a','theorem','',0,'e','t','s',?,0)",
                )
                .unwrap();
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

        {
            let store = CorpusStore::open(&db_path).unwrap();
            store.exec(SCHEMA_SQL).unwrap();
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r02_{}", std::process::id()));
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
            let store = CorpusStore::open(&db_path).unwrap();
            store
                .exec("DELETE FROM decl_dep; DELETE FROM decl_structural_sig;")
                .unwrap();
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r03_{}", std::process::id()));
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
            let store = CorpusStore::open(&db_path).unwrap();
            store
                .exec("DELETE FROM decl_dep; DELETE FROM decl_structural_sig;")
                .unwrap();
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r04_{}", std::process::id()));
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r05_{}", std::process::id()));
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r09_{}", std::process::id()));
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
        {
            let store = CorpusStore::open(&db_path).unwrap();
            store.exec("DELETE FROM decl_dep;").unwrap();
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r10_{}", std::process::id()));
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
            let store = CorpusStore::open(&db_path).unwrap();
            store.exec("DELETE FROM decl_dep;").unwrap();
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r11_{}", std::process::id()));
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
        let dir = std::env::temp_dir().join(format!("aleph_ir_dv_r12_{}", std::process::id()));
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
        {
            let store = CorpusStore::open(&db_path).unwrap();
            store
                .exec("UPDATE decl_dep SET target_name='Dep.C' WHERE target_name='Dep.B';")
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
