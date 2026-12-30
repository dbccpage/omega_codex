//! JSONL DAG analysis and witness verification use cases.
//!
//! AuthorityEffect: None.

use crate::domain::expr::{
    canonical_json, sha256_hex, Budget, ExprInterner, InternStop, DEFAULT_DEMAND,
    OBSERVATION_CONTRACT, REPRESENTATION_VERSION,
};
use crate::infrastructure::jsonl::{
    parse_json_bounded, read_bounded_line, LineRead, MAX_JSON_DEPTH,
};
use crate::outcome::{
    EngineError, EngineResult, MathematicalOutcome, ObstructionWitness, PartialReceipt,
    RefusalReason,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::io::BufRead;
use std::time::Instant;

/// Summary report emitted by `analyze_jsonl`.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DagStatsReport {
    pub declarations: usize,
    pub with_body: usize,
    pub kinds: BTreeMap<String, usize>,
    pub total_expr_nodes: usize,
    pub unique_dag_nodes: usize,
    pub residual_only_nodes: usize,
    pub report_count: usize,
    pub obstructed_reports: usize,
    pub first_obstruction_witness: Option<ObstructionWitness>,
    pub duplicate_identities: Vec<String>,
    pub reconstruction_failures: usize,
    pub root_keys_sha256: String,
    pub elapsed_us: u128,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub node_keys: Option<Vec<String>>,
}

/// Stream ExportIR JSONL, hash-cons all type/body trees, verify exact
/// reconstruction of every root, and compute partial `AbsorbedExpr` fiber stats.
pub fn analyze_jsonl<R: BufRead>(
    mut reader: R,
    budget: Budget,
    check_view_injective: bool,
    emit_node_keys: bool,
) -> EngineResult<DagStatsReport> {
    let started = Instant::now();
    let mut interner = ExprInterner::new();
    let mut declarations: usize = 0;
    let mut with_body: usize = 0;
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    let mut seen_ids: BTreeSet<(String, String)> = BTreeSet::new();
    let mut duplicate_identities: Vec<String> = Vec::new();
    let mut root_keys: Vec<Option<String>> = Vec::new();
    let mut reconstruction_failures: usize = 0;
    let mut input_bytes_read: usize = 0;
    let mut input_hasher = Sha256::new();
    let mut line_buf: Vec<u8> = Vec::new();
    let mut line_idx: usize = 0;

    loop {
        if let Some(limit_ms) = budget.max_time_ms {
            let elapsed_ms = started.elapsed().as_millis() as u64;
            if elapsed_ms >= limit_ms {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_time_ms".to_owned(),
                    limit: limit_ms,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms,
                }));
            }
        }
        let read_res = read_bounded_line(&mut reader, &mut line_buf, budget.max_record_bytes)
            .map_err(|e| EngineError::new("io-error", format!("line {}: {e}", line_idx + 1)))?;
        line_idx += 1;
        match read_res {
            LineRead::Eof => break,
            LineRead::TooLong(seen_len) => {
                input_bytes_read = input_bytes_read.saturating_add(seen_len);
                let limit = budget.max_record_bytes.unwrap_or(0) as u64;
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_record_bytes".to_owned(),
                    limit,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            // The interner holds the whole input's DAG and cannot spill.
            LineRead::MemoryCap(seen_len) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_memory".to_owned(),
                    limit: crate::infrastructure::memory_cap::cap_bytes().unwrap_or(0),
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read: input_bytes_read.saturating_add(seen_len),
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            LineRead::Line(()) => {}
        }
        input_bytes_read = input_bytes_read.saturating_add(line_buf.len());
        input_hasher.update(&line_buf);
        if let Some(limit) = budget.max_input_bytes {
            if input_bytes_read > limit {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_input_bytes".to_owned(),
                    limit: limit as u64,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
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
        if let Some(limit) = budget.max_decls {
            if declarations >= limit {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_decls".to_owned(),
                    limit: limit as u64,
                    counted_as: "completed".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
        }
        let json_limit = budget
            .max_expr_depth
            .map(|d| d.saturating_add(16))
            .unwrap_or(MAX_JSON_DEPTH);
        let row: Value = parse_json_bounded(trimmed, json_limit).map_err(|e| {
            EngineError::new("malformed-json", format!("line {line_idx}: {}", e.detail))
        })?;
        let obj = row.as_object().ok_or_else(|| {
            EngineError::new(
                "malformed-record",
                format!("line {}: expected JSON object", line_idx + 1),
            )
        })?;
        let name = obj
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                EngineError::new(
                    "malformed-record",
                    format!("line {}: missing string field 'name'", line_idx + 1),
                )
            })?
            .to_owned();
        let module = obj
            .get("module")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_owned();
        let kind = obj
            .get("kind")
            .and_then(Value::as_str)
            .unwrap_or("unknown")
            .to_owned();
        let type_tree = obj.get("type_tree").ok_or_else(|| {
            EngineError::new(
                "malformed-record",
                format!("line {}: missing 'type_tree'", line_idx + 1),
            )
        })?;
        let body_tree = obj.get("body_tree").filter(|v| !v.is_null());

        if !seen_ids.insert((module.clone(), name.clone())) {
            duplicate_identities.push(format!("{module}::{name}"));
        }

        let tid = match interner.intern_with_budget(type_tree, &budget, Some(&started), 0) {
            Ok(id) => id,
            Err(InternStop::Refused(reason)) => return Ok(MathematicalOutcome::Refused(reason)),
            Err(InternStop::BudgetHit(kind, limit)) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: kind.to_owned(),
                    limit,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            Err(InternStop::Error(e)) => return Err(e),
        };
        let rebuilt_type = interner.reconstruct(tid)?;
        if canonical_json(&rebuilt_type)? != canonical_json(type_tree)? {
            reconstruction_failures += 1;
        }
        let type_key = interner.node_key(tid).map(str::to_owned);

        let body_key = if let Some(bt) = body_tree {
            let bid = match interner.intern_with_budget(bt, &budget, Some(&started), 0) {
                Ok(id) => id,
                Err(InternStop::Refused(reason)) => {
                    return Ok(MathematicalOutcome::Refused(reason))
                }
                Err(InternStop::BudgetHit(kind, limit)) => {
                    return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                        budget_kind: kind.to_owned(),
                        limit,
                        counted_as: "attempted".to_owned(),
                        declarations_processed: declarations,
                        total_expr_nodes: interner.total_visits(),
                        unique_dag_nodes: interner.unique_nodes(),
                        input_bytes_read,
                        elapsed_ms: started.elapsed().as_millis() as u64,
                    }));
                }
                Err(InternStop::Error(e)) => return Err(e),
            };
            let rebuilt_body = interner.reconstruct(bid)?;
            if canonical_json(&rebuilt_body)? != canonical_json(bt)? {
                reconstruction_failures += 1;
            }
            with_body += 1;
            interner.node_key(bid).map(str::to_owned)
        } else {
            None
        };

        root_keys.push(type_key);
        root_keys.push(body_key);
        *kinds.entry(kind).or_insert(0) += 1;
        declarations += 1;
    }

    if declarations == 0 {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "empty-corpus".to_owned(),
            detail: "input JSONL contained zero declaration records".to_owned(),
        }));
    }
    if !duplicate_identities.is_empty() {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "duplicate-identity".to_owned(),
            detail: format!(
                "{} duplicate (module, name) identities; first: {}",
                duplicate_identities.len(),
                duplicate_identities[0]
            ),
        }));
    }
    if reconstruction_failures > 0 {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "reconstruction-failed".to_owned(),
            detail: format!("{reconstruction_failures} roots failed exact round-trip"),
        }));
    }

    let input_digest_bytes = input_hasher.finalize();
    let mut input_digest = String::with_capacity(7 + 64);
    input_digest.push_str("sha256:");
    for byte in input_digest_bytes {
        use std::fmt::Write;
        let _ = write!(&mut input_digest, "{byte:02x}");
    }
    let witness = interner.first_obstruction(&input_digest);
    if check_view_injective {
        if let Some(w) = witness {
            return Ok(MathematicalOutcome::Obstructed(w));
        }
    }

    let root_digest_payload = canonical_json(&json!(root_keys))?;
    let root_keys_sha256 = sha256_hex(root_digest_payload.as_bytes());
    let node_keys = if emit_node_keys {
        Some(interner.all_node_keys())
    } else {
        None
    };

    let report = DagStatsReport {
        declarations,
        with_body,
        kinds,
        total_expr_nodes: interner.total_visits(),
        unique_dag_nodes: interner.unique_nodes(),
        residual_only_nodes: interner.residual_only_nodes(),
        report_count: interner.report_count(),
        obstructed_reports: interner.obstructed_report_count(),
        first_obstruction_witness: witness,
        duplicate_identities,
        reconstruction_failures,
        root_keys_sha256,
        elapsed_us: started.elapsed().as_micros(),
        node_keys,
    };
    if let Some(limit) = budget.max_output_bytes {
        let encoded_len = serde_json::to_vec(&report)
            .map_err(|e| EngineError::new("serialization-error", e.to_string()))?
            .len();
        if encoded_len > limit {
            return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                budget_kind: "max_output_bytes".to_owned(),
                limit: limit as u64,
                counted_as: "completed".to_owned(),
                declarations_processed: declarations,
                total_expr_nodes: interner.total_visits(),
                unique_dag_nodes: interner.unique_nodes(),
                input_bytes_read,
                elapsed_ms: started.elapsed().as_millis() as u64,
            }));
        }
    }
    Ok(MathematicalOutcome::Accepted(report))
}

/// Receipt emitted by independent replay of a structural fiber-collision witness.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct WitnessVerificationReceipt {
    pub status: String,
    pub establishes: String,
    pub proves_mathematical_inequivalence: bool,
    pub input_digest: String,
    pub representation_version: String,
    pub observation_contract: String,
    pub demand: String,
    pub left_node_key: String,
    pub right_node_key: String,
    pub shared_observation_wire: String,
    pub checked_declarations: usize,
}

/// Independently replay and verify an `ObstructionWitness` against a raw JSONL corpus.
pub fn verify_witness<R: BufRead>(
    mut reader: R,
    witness: &ObstructionWitness,
    budget: Budget,
) -> EngineResult<WitnessVerificationReceipt> {
    if witness.representation_version != REPRESENTATION_VERSION {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "representation-mismatch".to_owned(),
            detail: format!(
                "expected {REPRESENTATION_VERSION}, got {}",
                witness.representation_version
            ),
        }));
    }
    if witness.observation_contract != OBSERVATION_CONTRACT {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "contract-mismatch".to_owned(),
            detail: format!(
                "expected {OBSERVATION_CONTRACT}, got {}",
                witness.observation_contract
            ),
        }));
    }
    if witness.demand != DEFAULT_DEMAND {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "demand-mismatch".to_owned(),
            detail: format!("expected {DEFAULT_DEMAND}, got {}", witness.demand),
        }));
    }
    if witness.left_node_key == witness.right_node_key {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "identical-expression-keys".to_owned(),
            detail: format!(
                "left and right node keys are identical: {}",
                witness.left_node_key
            ),
        }));
    }

    let started = Instant::now();
    let mut interner = ExprInterner::new();
    let mut hasher = Sha256::new();
    let mut buf: Vec<u8> = Vec::new();
    let mut input_bytes_read: usize = 0;
    let mut declarations: usize = 0;

    loop {
        match read_bounded_line(&mut reader, &mut buf, budget.max_record_bytes)
            .map_err(|e| EngineError::new("io-error", e.to_string()))?
        {
            LineRead::Eof => break,
            LineRead::TooLong(seen_len) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_record_bytes".to_owned(),
                    limit: budget.max_record_bytes.unwrap_or(0) as u64,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read: input_bytes_read.saturating_add(seen_len),
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            LineRead::MemoryCap(seen_len) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_memory".to_owned(),
                    limit: crate::infrastructure::memory_cap::cap_bytes().unwrap_or(0),
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read: input_bytes_read.saturating_add(seen_len),
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            LineRead::Line(()) => {}
        }
        input_bytes_read = input_bytes_read.saturating_add(buf.len());
        hasher.update(&buf);
        let line = std::str::from_utf8(&buf)
            .map_err(|e| EngineError::new("invalid-utf8", e.to_string()))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let json_limit = budget
            .max_expr_depth
            .map(|d| d.saturating_add(16))
            .unwrap_or(MAX_JSON_DEPTH);
        let row: Value = parse_json_bounded(trimmed, json_limit)
            .map_err(|e| EngineError::new("malformed-json", e.detail))?;
        let obj = row
            .as_object()
            .ok_or_else(|| EngineError::new("malformed-record", "expected JSON object"))?;
        let type_tree = obj
            .get("type_tree")
            .ok_or_else(|| EngineError::new("malformed-record", "missing type_tree"))?;
        match interner.intern_with_budget(type_tree, &budget, Some(&started), 0) {
            Ok(_) => {}
            Err(InternStop::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
            Err(InternStop::BudgetHit(kind, limit)) => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: kind.to_owned(),
                    limit,
                    counted_as: "attempted".to_owned(),
                    declarations_processed: declarations,
                    total_expr_nodes: interner.total_visits(),
                    unique_dag_nodes: interner.unique_nodes(),
                    input_bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
            Err(InternStop::Error(e)) => return Err(e),
        }
        if let Some(bt) = obj.get("body_tree").filter(|v| !v.is_null()) {
            match interner.intern_with_budget(bt, &budget, Some(&started), 0) {
                Ok(_) => {}
                Err(InternStop::Refused(r)) => return Ok(MathematicalOutcome::Refused(r)),
                Err(InternStop::BudgetHit(kind, limit)) => {
                    return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                        budget_kind: kind.to_owned(),
                        limit,
                        counted_as: "attempted".to_owned(),
                        declarations_processed: declarations,
                        total_expr_nodes: interner.total_visits(),
                        unique_dag_nodes: interner.unique_nodes(),
                        input_bytes_read,
                        elapsed_ms: started.elapsed().as_millis() as u64,
                    }));
                }
                Err(InternStop::Error(e)) => return Err(e),
            }
        }
        declarations += 1;
    }

    let mut actual_digest = String::with_capacity(7 + 64);
    actual_digest.push_str("sha256:");
    for b in hasher.finalize() {
        use std::fmt::Write;
        let _ = write!(&mut actual_digest, "{b:02x}");
    }
    if actual_digest != witness.input_digest {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "input-digest-mismatch".to_owned(),
            detail: format!(
                "witness expected {}, got {actual_digest}",
                witness.input_digest
            ),
        }));
    }
    let left_id = match interner.node_id_by_key(&witness.left_node_key) {
        Some(id) => id,
        None => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "missing-node-key".to_owned(),
                detail: format!(
                    "left_node_key not found in corpus: {}",
                    witness.left_node_key
                ),
            }));
        }
    };
    let right_id = match interner.node_id_by_key(&witness.right_node_key) {
        Some(id) => id,
        None => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "missing-node-key".to_owned(),
                detail: format!(
                    "right_node_key not found in corpus: {}",
                    witness.right_node_key
                ),
            }));
        }
    };
    if interner.node_shapes_equal(left_id, right_id) {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "identical-expression-structure".to_owned(),
            detail: "left and right expressions have identical structure".to_owned(),
        }));
    }
    let left_view = match interner.node_view_wire(left_id)? {
        Some(v) => v,
        None => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "missing-observation-report".to_owned(),
                detail: "left expression has no AbsorbedExpr report".to_owned(),
            }));
        }
    };
    let right_view = match interner.node_view_wire(right_id)? {
        Some(v) => v,
        None => {
            return Ok(MathematicalOutcome::Refused(RefusalReason {
                code: "missing-observation-report".to_owned(),
                detail: "right expression has no AbsorbedExpr report".to_owned(),
            }));
        }
    };
    if left_view != right_view {
        return Ok(MathematicalOutcome::Refused(RefusalReason {
            code: "distinct-observation-reports".to_owned(),
            detail: format!("left report {left_view} != right report {right_view}"),
        }));
    }
    let _ = interner.reconstruct(left_id)?;
    let _ = interner.reconstruct(right_id)?;

    Ok(MathematicalOutcome::Accepted(WitnessVerificationReceipt {
        status: "verified".to_owned(),
        establishes: "structural-fiber-collision-only".to_owned(),
        proves_mathematical_inequivalence: false,
        input_digest: actual_digest,
        representation_version: witness.representation_version.clone(),
        observation_contract: witness.observation_contract.clone(),
        demand: witness.demand.clone(),
        left_node_key: witness.left_node_key.clone(),
        right_node_key: witness.right_node_key.clone(),
        shared_observation_wire: left_view,
        checked_declarations: declarations,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;

    #[test]
    fn shared_subterms_hash_cons_and_reconstruct_arbitrarily_large_nat() {
        let big = "12345678901234567890123456789012345678901234567890";
        let line = format!(
            r#"{{"module":"Aleph.«α.β»","name":"Aleph.big","kind":"def","level_params":[],"type_tree":["c",[null,"Nat"],[]],"body_tree":["@",["@",["c",[null,"Nat"],[]],["nat",{big}]],["@",["c",[null,"Nat"],[]],["nat",{big}]]]}}"#
        );
        let out = analyze_jsonl(Cursor::new(line), Budget::unbounded(), false, true)
            .expect("no engine error");
        match out {
            MathematicalOutcome::Accepted(report) => {
                assert_eq!(report.declarations, 1);
                assert_eq!(report.with_body, 1);
                assert_eq!(report.reconstruction_failures, 0);
                assert_eq!(report.unique_dag_nodes, 4);
                assert_eq!(report.total_expr_nodes, 8);
                assert_eq!(report.residual_only_nodes, 3);
                assert_eq!(report.report_count, 1);
                assert_eq!(report.obstructed_reports, 0);
            }
            other => panic!("unexpected outcome: {other:?}"),
        }
    }

    #[test]
    fn absorbed_expr_forgets_universe_levels_and_reports_obstruction() {
        let lines = concat!(
            r#"{"module":"M","name":"a","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["u",0]]],"body_tree":null}"#,
            "\n",
            r#"{"module":"M","name":"b","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["s",["u",0]]]],"body_tree":null}"#,
            "\n"
        );
        let out = analyze_jsonl(Cursor::new(lines), Budget::unbounded(), true, false)
            .expect("no engine error");
        match out {
            MathematicalOutcome::Obstructed(w) => {
                assert_eq!(w.kind, "absorbed-expr-fiber-collision");
                assert_eq!(w.fiber_size, 2);
                assert_ne!(w.left_node_id, w.right_node_id);
            }
            other => panic!("expected obstructed, got {other:?}"),
        }
    }

    #[test]
    fn empty_corpus_and_duplicate_identity_refuse() {
        let empty = analyze_jsonl(Cursor::new("  \n"), Budget::unbounded(), false, false)
            .expect("no engine error");
        assert!(matches!(empty, MathematicalOutcome::Refused(r) if r.code == "empty-corpus"));

        let dup = concat!(
            r#"{"module":"M","name":"x","kind":"def","type_tree":["sort",["0"]],"body_tree":null}"#,
            "\n",
            r#"{"module":"M","name":"x","kind":"def","type_tree":["sort",["0"]],"body_tree":null}"#,
            "\n"
        );
        let out = analyze_jsonl(Cursor::new(dup), Budget::unbounded(), false, false)
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "duplicate-identity"));
    }

    #[test]
    fn budget_exhaustion_is_outcome_not_engine_error() {
        let line = r#"{"module":"M","name":"x","kind":"def","type_tree":["pi",0,["sort",["0"]],["v",0]],"body_tree":null}"#;
        let out = analyze_jsonl(
            Cursor::new(line),
            Budget {
                max_nodes: Some(2),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            out,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                limit: 2,
                unique_dag_nodes: 2,
                ..
            })
        ));
    }

    #[test]
    fn repeated_identical_subterms_hit_max_expr_visits_and_deep_nesting_hits_depth() {
        let line = r#"{"module":"M","name":"r","kind":"def","type_tree":["@",["@",["sort",["0"]],["sort",["0"]]],["@",["sort",["0"]],["sort",["0"]]]],"body_tree":null}"#;
        let visits_out = analyze_jsonl(
            Cursor::new(line),
            Budget {
                max_expr_visits: Some(3),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            visits_out,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 3,
                ..
            }) if budget_kind == "max_expr_visits"
        ));

        let depth_out = analyze_jsonl(
            Cursor::new(line),
            Budget {
                max_expr_depth: Some(1),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            depth_out,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 1,
                ..
            }) if budget_kind == "max_expr_depth"
        ));
    }

    #[test]
    fn malformed_json_is_engine_error_and_bad_arity_is_refused() {
        let bad_json = analyze_jsonl(Cursor::new("{not json"), Budget::unbounded(), false, false);
        assert!(bad_json.is_err());

        let bad_arity = r#"{"module":"M","name":"x","kind":"def","type_tree":["pi",0,["sort",["0"]]],"body_tree":null}"#;
        let out = analyze_jsonl(Cursor::new(bad_arity), Budget::unbounded(), false, false)
            .expect("bad arity is a structured refusal");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "malformed-arity"));
    }

    #[test]
    fn bool_is_rejected_where_nonneg_int_required() {
        let bool_bvar =
            r#"{"module":"M","name":"x","kind":"def","type_tree":["v",true],"body_tree":null}"#;
        let out = analyze_jsonl(Cursor::new(bool_bvar), Budget::unbounded(), false, false)
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "malformed-expr"));
    }

    #[test]
    fn witness_verification_accepts_valid_and_rejects_tampered_inputs() {
        let corpus = concat!(
            r#"{"module":"M","name":"a","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["u",0]]],"body_tree":null}"#,
            "\n",
            r#"{"module":"M","name":"b","kind":"def","level_params":["u"],"type_tree":["c",[null,"Eq"],[["s",["u",0]]]],"body_tree":null}"#,
            "\n"
        );
        let witness = match analyze_jsonl(Cursor::new(corpus), Budget::unbounded(), true, false)
            .expect("no engine error")
        {
            MathematicalOutcome::Obstructed(w) => w,
            other => panic!("expected obstructed, got {other:?}"),
        };

        match verify_witness(Cursor::new(corpus), &witness, Budget::unbounded())
            .expect("no engine error")
        {
            MathematicalOutcome::Accepted(receipt) => {
                assert_eq!(receipt.status, "verified");
                assert_eq!(receipt.establishes, "structural-fiber-collision-only");
                assert!(!receipt.proves_mathematical_inequivalence);
                assert_eq!(receipt.checked_declarations, 2);
            }
            other => panic!("expected accepted witness verification, got {other:?}"),
        }

        let altered = format!("{corpus}\n");
        let out = verify_witness(Cursor::new(altered), &witness, Budget::unbounded())
            .expect("no engine error");
        assert!(
            matches!(out, MathematicalOutcome::Refused(r) if r.code == "input-digest-mismatch")
        );

        let mut bad_contract = witness.clone();
        bad_contract.observation_contract = "wrong".to_owned();
        let out = verify_witness(Cursor::new(corpus), &bad_contract, Budget::unbounded())
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "contract-mismatch"));

        let mut same_keys = witness.clone();
        same_keys.right_node_key = same_keys.left_node_key.clone();
        let out = verify_witness(Cursor::new(corpus), &same_keys, Budget::unbounded())
            .expect("no engine error");
        assert!(
            matches!(out, MathematicalOutcome::Refused(r) if r.code == "identical-expression-keys")
        );

        let mut missing_key = witness.clone();
        missing_key.right_node_key = "deadbeef".to_owned();
        let out = verify_witness(Cursor::new(corpus), &missing_key, Budget::unbounded())
            .expect("no engine error");
        assert!(matches!(out, MathematicalOutcome::Refused(r) if r.code == "missing-node-key"));
    }

    #[test]
    fn oversized_record_large_scalar_output_budget_and_single_record_timeout() {
        let big_str = "x".repeat(200);
        let line = format!(
            r#"{{"module":"M","name":"s","kind":"def","type_tree":["str","{big_str}"],"body_tree":null}}"#
        );
        let out_rec = analyze_jsonl(
            Cursor::new(&line),
            Budget {
                max_record_bytes: Some(32),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            out_rec,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 32,
                ..
            }) if budget_kind == "max_record_bytes"
        ));

        let out_scalar = analyze_jsonl(
            Cursor::new(&line),
            Budget {
                max_scalar_bytes: Some(16),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            out_scalar,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 16,
                ..
            }) if budget_kind == "max_scalar_bytes"
        ));

        let out_bytes = analyze_jsonl(
            Cursor::new(&line),
            Budget {
                max_output_bytes: Some(16),
                ..Budget::unbounded()
            },
            false,
            true,
        )
        .expect("no engine error");
        assert!(matches!(
            out_bytes,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 16,
                ..
            }) if budget_kind == "max_output_bytes"
        ));

        let out_time = analyze_jsonl(
            Cursor::new(&line),
            Budget {
                max_time_ms: Some(0),
                ..Budget::unbounded()
            },
            false,
            false,
        )
        .expect("no engine error");
        assert!(matches!(
            out_time,
            MathematicalOutcome::BudgetExhausted(PartialReceipt {
                ref budget_kind,
                limit: 0,
                ..
            }) if budget_kind == "max_time_ms"
        ));
    }
}
