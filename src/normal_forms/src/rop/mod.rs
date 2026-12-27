//! Typed result-or-refusal carriers ported from
//! `python/normal_forms/rop/{ok,err,refusal,result}.py`.
//!
//! A refusal carries a canonical terminal, a defect code, and an evidence
//! boundary. Conversion from a refusal never escalates authority: every
//! carrier in this module reports `AuthorityEffect::None`.
//!
//! AuthorityEffect: None. `certified_implies_authorized: false`.

use crate::contracts::{AuthorityEffect, CanonicalTerminal};
use std::collections::BTreeMap;
use std::fmt;

/// Typed construction errors returned by [`Refusal::new`] and [`Refusal::refuse`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RefusalBuildError {
    InvalidCode,
    EmptyMessage,
    BlankLocus,
}

impl fmt::Display for RefusalBuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidCode => write!(f, "code must be a canonical identifier"),
            Self::EmptyMessage => write!(f, "message must be a non-empty string"),
            Self::BlankLocus => write!(f, "locus must be non-empty when present"),
        }
    }
}

impl std::error::Error for RefusalBuildError {}

/// Identifier rule from `rop/refusal.py`: first character alphanumeric,
/// remaining characters in `[A-Za-z0-9._:/@-]`, non-empty after trimming.
fn is_identifier(value: &str) -> bool {
    let trimmed = value.trim();
    let mut chars = trimmed.chars();
    match chars.next() {
        Some(first) if first.is_ascii_alphanumeric() => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | ':' | '/' | '@' | '-'))
}

fn is_nonempty_text(value: &str) -> bool {
    !value.trim().is_empty()
}

/// Structured refusal: canonical terminal + defect code + evidence boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refusal {
    pub code: String,
    pub message: String,
    pub locus: String,
    pub terminal: CanonicalTerminal,
    pub details: BTreeMap<String, String>,
    pub authority_effect: AuthorityEffect,
}

impl Refusal {
    /// Builds a refusal, returning a typed [`RefusalBuildError`] when a field fails validation.
    pub fn new(
        code: &str,
        message: &str,
        locus: &str,
        terminal: CanonicalTerminal,
        details: BTreeMap<String, String>,
    ) -> Result<Self, RefusalBuildError> {
        if !is_identifier(code) {
            return Err(RefusalBuildError::InvalidCode);
        }
        if !is_nonempty_text(message) {
            return Err(RefusalBuildError::EmptyMessage);
        }
        if !locus.is_empty() && !is_nonempty_text(locus) {
            return Err(RefusalBuildError::BlankLocus);
        }
        Ok(Self {
            code: code.trim().to_string(),
            message: message.trim().to_string(),
            locus: locus.trim().to_string(),
            terminal,
            details,
            authority_effect: AuthorityEffect::None,
        })
    }

    /// Refusal with terminal `Refuse` and no detail rows.
    pub fn refuse(code: &str, message: &str) -> Result<Self, RefusalBuildError> {
        Self::new(
            code,
            message,
            "",
            CanonicalTerminal::Refuse,
            BTreeMap::new(),
        )
    }

    /// Infallible constructor for call sites whose code/message constants are
    /// already known to satisfy the identifier and text rules.
    pub fn simple(code: &str, message: &str, terminal: CanonicalTerminal) -> Self {
        Self {
            code: code.to_string(),
            message: message.to_string(),
            locus: String::new(),
            terminal,
            details: BTreeMap::new(),
            authority_effect: AuthorityEffect::None,
        }
    }

    /// Computational refusal used for checked-arithmetic overflow. This is a
    /// refusal of the computation, not a refutation of the underlying claim.
    pub fn overflow(locus: &str) -> Self {
        Self {
            code: "COMPUTATIONAL_OVERFLOW".to_string(),
            message: "checked arithmetic overflow".to_string(),
            locus: locus.to_string(),
            terminal: CanonicalTerminal::BudgetUnknown,
            details: BTreeMap::new(),
            authority_effect: AuthorityEffect::None,
        }
    }

    /// Non-escalation check: a refusal stays a refusal and gains no authority.
    pub fn is_non_escalating(&self) -> bool {
        self.authority_effect == AuthorityEffect::None
            && matches!(
                self.terminal,
                CanonicalTerminal::Refuse
                    | CanonicalTerminal::Reject
                    | CanonicalTerminal::Abstain
                    | CanonicalTerminal::BudgetUnknown
                    | CanonicalTerminal::Unsupported
                    | CanonicalTerminal::ClosureFailure
                    | CanonicalTerminal::Quarantine
            )
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} at {}", self.code, self.message, self.locus)
    }
}

impl std::error::Error for Refusal {}

/// Unified ROP result (`rop/result.py`): `Ok`, generic `Err`, or `Refused`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RopResult<T, E> {
    Ok(T),
    Err(E),
    Refused(Refusal),
}

impl<T, E> RopResult<T, E> {
    pub fn is_ok(&self) -> bool {
        matches!(self, Self::Ok(_))
    }

    pub fn is_refusal(&self) -> bool {
        matches!(self, Self::Refused(_))
    }

    pub fn map<U, F: FnOnce(T) -> U>(self, f: F) -> RopResult<U, E> {
        match self {
            Self::Ok(v) => RopResult::Ok(f(v)),
            Self::Err(e) => RopResult::Err(e),
            Self::Refused(r) => RopResult::Refused(r),
        }
    }

    pub fn and_then<U, F: FnOnce(T) -> RopResult<U, E>>(self, f: F) -> RopResult<U, E> {
        match self {
            Self::Ok(v) => f(v),
            Self::Err(e) => RopResult::Err(e),
            Self::Refused(r) => RopResult::Refused(r),
        }
    }

    /// Authority carried by any variant: always `None`.
    pub fn authority_effect(&self) -> AuthorityEffect {
        AuthorityEffect::None
    }
}

/// `sequence` from `rop/result.py`: first non-Ok variant wins, in order.
pub fn sequence<T, E: Clone>(results: Vec<RopResult<T, E>>) -> RopResult<Vec<T>, E> {
    let mut values = Vec::new();
    for r in results {
        match r {
            RopResult::Ok(v) => values.push(v),
            RopResult::Err(e) => return RopResult::Err(e),
            RopResult::Refused(r) => return RopResult::Refused(r),
        }
    }
    RopResult::Ok(values)
}

/// `traverse` from `rop/result.py`.
pub fn traverse<T, U, E: Clone>(
    items: Vec<T>,
    f: impl Fn(T) -> RopResult<U, E>,
) -> RopResult<Vec<U>, E> {
    sequence(items.into_iter().map(f).collect())
}
