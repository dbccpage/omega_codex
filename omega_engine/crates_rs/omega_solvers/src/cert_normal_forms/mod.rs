//! Finite normal-form checks and bounded graph rewriting moved from the PFP
//! Python mathematics context. AuthorityEffect: None.
//!
//! Each submodule is data plus functions. `wire` decodes a JSON request,
//! runs one function and answers `{"ok": ...}` or `{"error": {"code",
//! "message"}}`. A refusal is a decided answer, never a fallback. The message
//! strings follow the retired Python text so callers keep their wording.

pub mod bqnf;
pub mod bqnf_cochain;
pub mod chase;
pub mod finite_dpo;
pub mod micnf;
pub mod pyrepr;
pub mod relational;
pub mod tsnf;
pub mod wire;

/// A typed refusal with a stable code and the retired Python message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    pub code: &'static str,
    pub message: String,
}

impl Refusal {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

pub type Outcome<T> = Result<T, Refusal>;
