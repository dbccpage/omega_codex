//! Structured error definitions for `aleph`.

use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", content = "detail", rename_all = "snake_case")]
pub enum AlephError {
    MalformedInput(String),
    DimensionMismatch {
        expected: usize,
        actual: usize,
        context: String,
    },
    OutOfRange {
        field: String,
        detail: String,
    },
    InvalidPartition(String),
    InvalidInvolution(String),
    InvalidGeometry(String),
    DivisionByZero(String),
    ArithmeticOverflow(String),
    SerializationFailed(String),
    InternalInvariant(String),
    DomainDefect {
        code: String,
        detail: String,
    },
}

impl fmt::Display for AlephError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AlephError::MalformedInput(msg) => write!(f, "malformed input: {msg}"),
            AlephError::DimensionMismatch {
                expected,
                actual,
                context,
            } => write!(
                f,
                "dimension mismatch in {context}: expected {expected}, actual {actual}"
            ),
            AlephError::OutOfRange { field, detail } => {
                write!(f, "out of range ({field}): {detail}")
            }
            AlephError::InvalidPartition(msg) => write!(f, "invalid partition: {msg}"),
            AlephError::InvalidInvolution(msg) => write!(f, "invalid involution: {msg}"),
            AlephError::InvalidGeometry(msg) => write!(f, "invalid geometry: {msg}"),
            AlephError::DivisionByZero(msg) => write!(f, "division by zero: {msg}"),
            AlephError::ArithmeticOverflow(msg) => write!(f, "arithmetic overflow: {msg}"),
            AlephError::SerializationFailed(msg) => write!(f, "serialization failed: {msg}"),
            AlephError::InternalInvariant(msg) => {
                write!(f, "internal invariant violation: {msg}")
            }
            AlephError::DomainDefect { code, detail } => {
                write!(f, "{code}: {detail}")
            }
        }
    }
}

impl std::error::Error for AlephError {}
