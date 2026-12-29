//! Deprecated compatibility shim re-exporting [`super::immune_port`].
//!
//! Retained temporarily so existing `tests/immune.rs` imports resolve cleanly while new family
//! callers bind through [`super::immune_port::FamilyImmunePort`] / [`ImmuneScreenPort`].
//!
//! AuthorityEffect: None.

pub use super::immune_port::{
    custody, decide, screen, signal1, signal1_digest, support, Danger, Decision, Disposition,
    FamilyImmunePort, Fate, ImmuneScreenDisposition, ImmuneScreenPort, ImmuneScreenRefusalV1,
    ImmuneScreenRequestV1, ImmuneScreenVerdictV1, LocalImmuneScreenPort, Match, Observation, Rule,
    DANGER_KINDS, FORBIDDEN_OBSERVERS, HOST_OBSERVERS, MATCHER, SUPPORT_BUDGET, SUPPORT_NEEDED,
};
