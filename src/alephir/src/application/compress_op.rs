//! Demand-relative omega compression application orchestration.
//!
//! AuthorityEffect: None.

use crate::domain::compress::{compress_under_demand, CompressInput, CompressionReceipt};
use crate::outcome::{
    EngineResult, MathematicalOutcome, PartialReceipt, RefusalReason, UnresolvedReason,
};
use serde_json::Value;

pub fn run_compress_raw(
    input: &CompressInput,
) -> Result<CompressionReceipt, crate::outcome::EngineError> {
    compress_under_demand(input)
}

pub fn run_compress(
    input: &CompressInput,
    strict_budget: bool,
) -> EngineResult<CompressionReceipt> {
    let receipt = compress_under_demand(input)?;
    match receipt.outcome.as_str() {
        "ACCEPTED" | "REPAIRED_WITH_RESIDUAL" => Ok(MathematicalOutcome::Accepted(receipt)),
        "UNRESOLVED" => {
            let detail = if receipt.notes.is_empty() {
                "compression unresolved".to_owned()
            } else {
                receipt.notes.join("; ")
            };
            Ok(MathematicalOutcome::Unresolved(UnresolvedReason::new(
                "compression-unresolved",
                detail,
            )))
        }
        _ => {
            if strict_budget {
                if let (Some(rc), Some(cb)) = (receipt.repair_cost, receipt.cost_budget) {
                    if crate::domain::compress::cost_exceeds_budget(rc, cb) {
                        return Ok(MathematicalOutcome::BudgetExhausted(PartialReceipt {
                            budget_kind: "cost_budget".to_owned(),
                            limit: if cb.is_finite() && cb >= 0.0 {
                                cb as u64
                            } else {
                                0
                            },
                            counted_as: "classes_added".to_owned(),
                            declarations_processed: receipt.carrier_size,
                            total_expr_nodes: receipt.retained_classes,
                            unique_dag_nodes: receipt.carrier_size,
                            input_bytes_read: 0,
                            elapsed_ms: 0,
                        }));
                    }
                }
            }
            let code = receipt
                .witness
                .as_ref()
                .and_then(|w| w.get("code"))
                .and_then(Value::as_str)
                .unwrap_or("compression-refused");
            let detail = if receipt.notes.is_empty() {
                "compression refused".to_owned()
            } else {
                receipt.notes.join("; ")
            };
            Ok(MathematicalOutcome::Refused(
                RefusalReason::compression_refused(code, detail),
            ))
        }
    }
}
