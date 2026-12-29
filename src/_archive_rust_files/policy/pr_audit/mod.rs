//! PR-audit REFUTE and VERIFY decisions. AuthorityEffect: None.
//!
//! Ported from the retired Python `cicd_process_flow` domain
//! (`control_replay.py`, `verification.py`, `evaluate_refute.py` and the
//! pre-runtime checks of `execute_verify.py`). Inputs are JSON wire values;
//! every refusal carries a stable code. A decided result names what the
//! evidence shows and never grants execution authority.
//!
//! Semantics kept from the Python:
//! - a refuted subject never proceeds: one deviating control refutes;
//! - the caller cannot pick a disposition: it is derived from the digests;
//! - a forged ALLOW is caught: the preflight digest is recomputed.

pub mod refute;
pub mod verify;
mod wire;

/// Typed refusal at the PR-audit wire boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrAuditRefusal {
    pub code: &'static str,
    pub message: String,
}

impl PrAuditRefusal {
    pub(crate) fn code(code: &'static str) -> Self {
        Self {
            code,
            message: code.to_owned(),
        }
    }

    pub(crate) fn with_message(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for PrAuditRefusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for PrAuditRefusal {}
