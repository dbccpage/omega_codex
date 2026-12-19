//! Versioned mathematical outcome and infrastructure error contracts.
//!
//! AuthorityEffect: None.
//!
//! Discovering an obstruction, refusing an invalid transformation, hitting a
//! resource budget, or leaving a claim unresolved are valid mathematical
//! outcomes, distinct from infrastructure errors (`EngineError`).

use serde::{Deserialize, Serialize};
use std::fmt;

pub const ENGINE_RESULT_SCHEMA: &str = "aleph_ir.engine_result/v1";
pub const AUTHORITY_EFFECT: &str = "None";

/// Witnessed separation or collision produced by a mathematical check.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct ObstructionWitness {
    pub kind: String,
    pub report_id: usize,
    pub left_node_id: usize,
    pub right_node_id: usize,
    pub fiber_size: usize,
    pub detail: String,
}

/// Stable refusal reason for invalid inputs, violated invariants, or unsafe requests.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct RefusalReason {
    pub code: String,
    pub detail: String,
}

/// Explicit unresolved status (never conflated with impossibility or inequivalence).
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct UnresolvedReason {
    pub code: String,
    pub detail: String,
}

/// Partial progress receipt emitted when a caller-supplied resource budget is hit.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct PartialReceipt {
    pub budget_kind: String,
    pub limit: usize,
    pub declarations_processed: usize,
    pub total_expr_nodes: usize,
    pub unique_dag_nodes: usize,
}

/// Mathematical computation outcome, separated from infrastructure failures.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
#[serde(tag = "outcome", content = "payload", rename_all = "snake_case")]
pub enum MathematicalOutcome<T> {
    Accepted(T),
    Obstructed(ObstructionWitness),
    Refused(RefusalReason),
    Unresolved(UnresolvedReason),
    BudgetExhausted(PartialReceipt),
}

impl<T> MathematicalOutcome<T> {
    /// Deterministic CLI exit code for the outcome variant.
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::Accepted(_) => 0,
            Self::Obstructed(_) => 10,
            Self::Refused(_) => 11,
            Self::Unresolved(_) => 12,
            Self::BudgetExhausted(_) => 13,
        }
    }
}

/// Infrastructure or malformed-transport failure (distinct from mathematical outcomes).
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct EngineError {
    pub code: String,
    pub detail: String,
}

impl EngineError {
    pub fn new(code: impl Into<String>, detail: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            detail: detail.into(),
        }
    }
}

impl fmt::Display for EngineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.detail.is_empty() {
            f.write_str(&self.code)
        } else {
            write!(f, "{}: {}", self.code, self.detail)
        }
    }
}

impl std::error::Error for EngineError {}

pub type EngineResult<T> = Result<MathematicalOutcome<T>, EngineError>;

/// Versioned wire envelope returned by the `aleph-ir` subprocess interface.
#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct EngineEnvelope<T> {
    pub schema: String,
    pub authority_effect: String,
    #[serde(flatten)]
    pub result: MathematicalOutcome<T>,
}

impl<T> EngineEnvelope<T> {
    pub fn wrap(result: MathematicalOutcome<T>) -> Self {
        Self {
            schema: ENGINE_RESULT_SCHEMA.to_owned(),
            authority_effect: AUTHORITY_EFFECT.to_owned(),
            result,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn outcome_exit_codes_are_distinct() {
        let codes = [
            MathematicalOutcome::<()>::Accepted(()).exit_code(),
            MathematicalOutcome::<()>::Obstructed(ObstructionWitness {
                kind: "view-fiber-collision".to_owned(),
                report_id: 1,
                left_node_id: 0,
                right_node_id: 1,
                fiber_size: 2,
                detail: "test".to_owned(),
            })
            .exit_code(),
            MathematicalOutcome::<()>::Refused(RefusalReason {
                code: "empty-corpus".to_owned(),
                detail: "none".to_owned(),
            })
            .exit_code(),
            MathematicalOutcome::<()>::Unresolved(UnresolvedReason {
                code: "replay-not-run".to_owned(),
                detail: "none".to_owned(),
            })
            .exit_code(),
            MathematicalOutcome::<()>::BudgetExhausted(PartialReceipt {
                budget_kind: "max_nodes".to_owned(),
                limit: 1,
                declarations_processed: 0,
                total_expr_nodes: 2,
                unique_dag_nodes: 1,
            })
            .exit_code(),
        ];
        for i in 0..codes.len() {
            for j in (i + 1)..codes.len() {
                assert_ne!(codes[i], codes[j]);
            }
        }
    }
}

