//! Generalization and structural condition application orchestration.
//!
//! AuthorityEffect: None.

use crate::domain::generalize::{
    anti_unify, canonical_condition, transport_certificate_with_universes, AntiUnifyOutcome,
    AntiUnifyResult, CanonicalCondition, TransportCertificate,
};
use crate::infrastructure::jsonl::{
    parse_json_bounded, read_bounded_line, LineRead, MAX_JSON_DEPTH,
};
use crate::infrastructure::store::{
    ConditionIndexReport, ConditionQueryHit, CorpusStore, RefusalOrError,
};
use crate::outcome::{
    EngineError, EngineResult, MathematicalOutcome, PartialReceipt, RefusalReason,
};
use serde_json::Value;
use std::io::BufRead;
use std::path::Path;
use std::time::Instant;

pub fn run_anti_unify(
    left: &Value,
    right: &Value,
    bijective_holes: bool,
    max_holes: Option<usize>,
) -> EngineResult<AntiUnifyResult> {
    let started = Instant::now();
    match anti_unify(left, right, bijective_holes, max_holes)? {
        AntiUnifyOutcome::Complete(res) => {
            if res.status == "refused" {
                Ok(MathematicalOutcome::Refused(
                    RefusalReason::generalization_refused(
                        res.refusal.as_deref().unwrap_or("generalization-refused"),
                        res.detail,
                    ),
                ))
            } else {
                Ok(MathematicalOutcome::Accepted(res))
            }
        }
        AntiUnifyOutcome::BudgetExhausted { holes_allocated } => {
            Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                budget_kind: "max_holes".to_owned(),
                limit: max_holes.unwrap_or(0) as u64,
                counted_as: "holes_allocated".to_owned(),
                declarations_processed: 0,
                total_expr_nodes: holes_allocated,
                unique_dag_nodes: holes_allocated,
                input_bytes_read: 0,
                elapsed_ms: started.elapsed().as_millis() as u64,
            }))
        }
    }
}

pub fn run_anti_unify_batch<R: BufRead>(
    mut reader: R,
    bijective_holes: bool,
    max_holes: Option<usize>,
) -> EngineResult<Vec<AntiUnifyResult>> {
    let started = Instant::now();
    let mut line_buf = Vec::new();
    let mut line_idx = 0usize;
    let mut bytes_read = 0usize;
    let mut results = Vec::new();

    loop {
        let res = read_bounded_line(&mut reader, &mut line_buf, None)
            .map_err(|e| EngineError::new("io-error", format!("line {}: {e}", line_idx + 1)))?;
        line_idx += 1;
        match res {
            LineRead::Eof => break,
            LineRead::MemoryCap(_) => {
                return Ok(MathematicalOutcome::Refused(RefusalReason::new(
                    crate::infrastructure::memory_cap::REFUSAL_CODE,
                    crate::infrastructure::memory_cap::refusal_detail(&format!("anti-unify batch: line {line_idx}")),
                )));
            }
            LineRead::TooLong(_) => {
                return Err(EngineError::new("io-error", "unexpected line length bound"));
            }
            LineRead::Line(()) => {}
        }
        bytes_read = bytes_read.saturating_add(line_buf.len());
        let text = std::str::from_utf8(&line_buf)
            .map_err(|e| EngineError::new("invalid-utf8", format!("line {line_idx}: {e}")))?;
        let trimmed = text.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val = parse_json_bounded(trimmed, MAX_JSON_DEPTH).map_err(|e| {
            EngineError::new("malformed-json", format!("line {line_idx}: {}", e.detail))
        })?;
        let (left, right) = extract_pair(&val)?;
        match anti_unify(&left, &right, bijective_holes, max_holes)? {
            AntiUnifyOutcome::Complete(item) => results.push(item),
            AntiUnifyOutcome::BudgetExhausted { holes_allocated } => {
                return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                    budget_kind: "max_holes".to_owned(),
                    limit: max_holes.unwrap_or(0) as u64,
                    counted_as: "holes_allocated".to_owned(),
                    declarations_processed: results.len(),
                    total_expr_nodes: holes_allocated,
                    unique_dag_nodes: holes_allocated,
                    input_bytes_read: bytes_read,
                    elapsed_ms: started.elapsed().as_millis() as u64,
                }));
            }
        }
    }
    Ok(MathematicalOutcome::Accepted(results))
}

pub fn extract_pair(val: &Value) -> Result<(Value, Value), EngineError> {
    if let Some(arr) = val.as_array() {
        if arr.len() == 2 {
            return Ok((arr[0].clone(), arr[1].clone()));
        }
    }
    if let Some(obj) = val.as_object() {
        if let (Some(l), Some(r)) = (obj.get("left"), obj.get("right")) {
            return Ok((l.clone(), r.clone()));
        }
    }
    Err(EngineError::new(
        "malformed-pair",
        "expected JSON {\"left\": ..., \"right\": ...} or [left, right]",
    ))
}

pub fn run_canonical_condition(tree: &Value, universes: usize) -> EngineResult<CanonicalCondition> {
    match canonical_condition(tree, universes) {
        Ok(cond) => Ok(MathematicalOutcome::Accepted(cond)),
        Err(reason) => Ok(MathematicalOutcome::Refused(reason)),
    }
}

pub fn run_transport_cert(left: &Value, right: &Value) -> EngineResult<TransportCertificate> {
    run_transport_cert_with_universes(left, right, 0)
}

pub fn run_transport_cert_with_universes(
    left: &Value,
    right: &Value,
    universes: usize,
) -> EngineResult<TransportCertificate> {
    match transport_certificate_with_universes(left, right, universes) {
        Ok(cert) => Ok(MathematicalOutcome::Accepted(cert)),
        Err(reason) => Ok(MathematicalOutcome::Refused(reason)),
    }
}

pub fn run_index_conditions(db_path: &Path) -> EngineResult<ConditionIndexReport> {
    let store = CorpusStore::open(db_path)?;
    if let Err(stop) = store.check_existing_schema() {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }
    let report = store.index_conditions(db_path)?;
    Ok(MathematicalOutcome::Accepted(report))
}

pub fn run_query_conditions(
    db_path: &Path,
    kind: &str,
    name: &str,
) -> EngineResult<Vec<ConditionQueryHit>> {
    let store = CorpusStore::open_readonly(db_path)?;
    if let Err(stop) = store.check_existing_schema() {
        return match stop {
            RefusalOrError::Refused(r) => Ok(MathematicalOutcome::Refused(r)),
            RefusalOrError::Err(e) => Err(e),
        };
    }
    match store.query_conditions(kind, name)? {
        Ok(hits) => Ok(MathematicalOutcome::Accepted(hits)),
        Err(reason) => Ok(MathematicalOutcome::Refused(reason)),
    }
}
