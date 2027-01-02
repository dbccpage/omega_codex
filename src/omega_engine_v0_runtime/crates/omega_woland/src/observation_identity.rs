//! Count the same observation once (port of omega_codex DER-13001).
//!
//! Engine form of omega_codex `lean4/Reasoning/ObservationIdentity.lean`. A report carries a
//! tag (a name, digest or model session), a subject, a predicate, an evidence
//! span and a lineage (relays, origin last). Its observation is the origin of
//! its lineage. The count of witnesses for a subject and predicate is the number
//! of distinct origins among the bound reports about them; tags do not enter.
//! This is evidential independence only: distinct origins, not a statistical
//! claim about their errors (OWE-11001).
//! Spans and origin identifiers are declarations here; neither the evidence
//! record nor the reported lineage is authenticated by this module.
//!
//! [`bind`] gives the typed reason a report is not counted, so an engine can
//! refuse it instead of dropping it in silence. No floating point is used.
//! A count is not acceptance of the statement and not authorization.
//! AuthorityEffect: None.

use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub tag: String,
    pub subject: String,
    pub predicate: String,
    /// Half-open evidence span `[start, end)` in the origin's record.
    pub span: Option<(u64, u64)>,
    /// Relays first, origin last.
    pub lineage: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unbound {
    NoSpan,
    EmptySpan,
    NoLineage,
}

impl Unbound {
    pub fn code(self) -> &'static str {
        match self {
            Unbound::NoSpan => "REPORT_NO_SPAN",
            Unbound::EmptySpan => "REPORT_EMPTY_SPAN",
            Unbound::NoLineage => "REPORT_NO_LINEAGE",
        }
    }
}

impl Report {
    pub fn origin(&self) -> Option<&str> {
        self.lineage.last().map(String::as_str)
    }

    /// The raw relay operation from the formal model.
    /// Call [`bind`] before relaying: an empty lineage would make this relay the
    /// origin, as shown by the formal model's `relay_unbound_counterexample`.
    pub fn relayed_by(&self, relay: &str) -> Report {
        let mut r = self.clone();
        r.lineage.insert(0, relay.to_string());
        r
    }
}

/// The origin of a bound report, or why it is not bound.
pub fn bind(r: &Report) -> Result<&str, Unbound> {
    match r.span {
        None => return Err(Unbound::NoSpan),
        Some((a, b)) if a >= b => return Err(Unbound::EmptySpan),
        Some(_) => {}
    }
    r.origin().ok_or(Unbound::NoLineage)
}

/// Distinct origins of the bound reports about `subject, predicate`.
pub fn witness_origins<'a>(
    subject: &str,
    predicate: &str,
    reports: &'a [Report],
) -> BTreeSet<&'a str> {
    reports
        .iter()
        .filter(|r| r.subject == subject && r.predicate == predicate)
        .filter_map(|r| bind(r).ok())
        .collect()
}

pub fn witness_count(subject: &str, predicate: &str, reports: &[Report]) -> usize {
    witness_origins(subject, predicate, reports).len()
}

/// Bound reports about `subject, predicate`, counted with repetition.
pub fn bound_count(subject: &str, predicate: &str, reports: &[Report]) -> usize {
    reports
        .iter()
        .filter(|r| r.subject == subject && r.predicate == predicate && bind(r).is_ok())
        .count()
}

/// A declared two-witness contract holds when two distinct origins are bound.
pub fn two_witnesses(subject: &str, predicate: &str, reports: &[Report]) -> bool {
    witness_count(subject, predicate, reports) >= 2
}
