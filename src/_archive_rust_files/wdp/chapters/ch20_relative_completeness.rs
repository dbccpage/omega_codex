//! Chapter 20: five query statuses, and whether every query's status string is one
//! of them.
//!
//! Port of `ch20_relative_completeness.py` (reconstructed from the Python). The check
//! is membership of each status string in the five names; the statuses are disjoint
//! because they are distinct enum variants, which says nothing about any evaluator.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use super::{report, ChapterReport};
use crate::wdp::core_types::{mismatch, Outcome, Value};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum QueryStatus {
    Proved,
    Refuted,
    UndecidedWithinBudget,
    RefusedSyntax,
    OutOfProfile,
}

impl QueryStatus {
    pub const ALL: [QueryStatus; 5] = [
        QueryStatus::Proved,
        QueryStatus::Refuted,
        QueryStatus::UndecidedWithinBudget,
        QueryStatus::RefusedSyntax,
        QueryStatus::OutOfProfile,
    ];

    pub fn value(&self) -> &'static str {
        match self {
            QueryStatus::Proved => "PROVED",
            QueryStatus::Refuted => "REFUTED",
            QueryStatus::UndecidedWithinBudget => "UNDECIDED_WITHIN_BUDGET",
            QueryStatus::RefusedSyntax => "REFUSED_SYNTAX",
            QueryStatus::OutOfProfile => "OUT_OF_PROFILE",
        }
    }

    pub fn parse(s: &str) -> Option<QueryStatus> {
        Self::ALL.into_iter().find(|q| q.value() == s)
    }
}

/// Whether every query has a status that parses as a [`QueryStatus`].
pub fn evaluate_relative_completeness(query_evaluator: &BTreeMap<String, String>, queries: &[String]) -> bool {
    queries
        .iter()
        .all(|q| query_evaluator.get(q).and_then(|s| QueryStatus::parse(s)).is_some())
}

/// Five queries, one per status.
pub fn evaluate_ch20() -> Outcome<ChapterReport> {
    let names = ["q_tautology", "q_contradiction", "q_complex_hash", "q_malformed", "q_alien"];
    let queries: Vec<String> = names.iter().map(|s| (*s).to_owned()).collect();
    let map: BTreeMap<String, String> = names
        .iter()
        .zip(QueryStatus::ALL)
        .map(|(q, s)| ((*q).to_owned(), s.value().to_owned()))
        .collect();
    if !evaluate_relative_completeness(&map, &queries) {
        return Err(mismatch("Query evaluation failed 5-status exhaustiveness"));
    }
    Ok(report([
        ("chapter", Value::from(20i64)),
        ("all_queries_resolved_to_5_statuses", Value::from(true)),
        ("partition_statuses_count", Value::from(QueryStatus::ALL.len())),
    ]))
}
