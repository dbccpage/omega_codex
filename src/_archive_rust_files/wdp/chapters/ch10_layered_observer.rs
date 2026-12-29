//! Chapter 10: the kernel-inclusion preorder on linear observers, and the grammar
//! resolution bound.
//!
//! Port of `ch10_layered_observer.py` (reconstructed from the Python), with changes:
//! - `observer_family_order` decided the order from the names "identity" and "zero"
//!   and never read the matrices. This port decides ker(M1) ⊆ ker(M2) exactly, as
//!   rank([M1; M2]) == rank(M1) (the rows of M2 lie in the row space of M1).
//! - `grammar_resolution_bound` reported `respects_bound` without checking that the
//!   reports belong to the grammar, and called `|classes| > |grammar|` a detected
//!   collision. This port checks membership, reports whether a collision is forced by
//!   counting, and returns an actual pair of classes with the same report if one exists.
//! - Dropped: `quotient_observer_bound` returned its input unchanged.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, require_rectangular, rint, Matrix, Outcome, Value};
use crate::wdp::linalg::rank;

/// Pairs (a, b) with ker(O_a) ⊆ ker(O_b), names in sorted order. All observers must
/// have at least one row and the same number of columns.
pub fn observer_family_order(observers: &BTreeMap<String, Matrix>) -> Outcome<Vec<(String, String)>> {
    let mut cols: Option<usize> = None;
    for (name, m) in observers {
        if m.is_empty() {
            return Err(invalid(format!("Observer '{name}' has no rows")));
        }
        let c = require_rectangular(m, name)?;
        if *cols.get_or_insert(c) != c {
            return Err(invalid("Observers must act on the same space"));
        }
    }
    let mut pairs = Vec::new();
    for (n1, m1) in observers {
        let r1 = rank(m1);
        for (n2, m2) in observers {
            let mut stacked = m1.clone();
            stacked.extend(m2.iter().cloned());
            if rank(&stacked) == r1 {
                pairs.push((n1.clone(), n2.clone()));
            }
        }
    }
    Ok(pairs)
}

/// Result of [`grammar_resolution_bound`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrammarResolution {
    pub classes_count: usize,
    pub grammar_size: usize,
    pub visible_reports_count: usize,
    pub reports_in_grammar: bool,
    pub respects_bound: bool,
    pub pigeonhole_forced: bool,
    pub collision_witness: Option<(String, String)>,
}

/// Visible reports of the classes against the grammar vocabulary.
pub fn grammar_resolution_bound(
    classes: &[String],
    report_map: &BTreeMap<String, String>,
    grammar: &[String],
) -> Outcome<GrammarResolution> {
    let mut reports = Vec::with_capacity(classes.len());
    for c in classes {
        reports.push(
            report_map
                .get(c)
                .ok_or_else(|| invalid(format!("Class '{c}' has no report")))?,
        );
    }
    let vocab: BTreeSet<&String> = grammar.iter().collect();
    let visible: BTreeSet<&String> = reports.iter().copied().collect();
    let in_grammar = visible.iter().all(|r| vocab.contains(r));
    let mut witness = None;
    'outer: for i in 0..classes.len() {
        for j in i + 1..classes.len() {
            if reports[i] == reports[j] && classes[i] != classes[j] {
                witness = Some((classes[i].clone(), classes[j].clone()));
                break 'outer;
            }
        }
    }
    Ok(GrammarResolution {
        classes_count: classes.len(),
        grammar_size: vocab.len(),
        visible_reports_count: visible.len(),
        reports_in_grammar: in_grammar,
        respects_bound: in_grammar && visible.len() <= vocab.len(),
        pigeonhole_forced: classes.len() > vocab.len(),
        collision_witness: witness,
    })
}

/// Four states on a two-word grammar (a collision exists), and identity versus zero
/// on Q^2 in the kernel order.
pub fn evaluate_ch10() -> Outcome<ChapterReport> {
    let s = |x: &str| x.to_owned();
    let states = vec![s("s1"), s("s2"), s("s3"), s("s4")];
    let grammar = vec![s("alpha"), s("beta")];
    let rm: BTreeMap<String, String> = [("s1", "alpha"), ("s2", "alpha"), ("s3", "beta"), ("s4", "beta")]
        .iter()
        .map(|(a, b)| (s(a), s(b)))
        .collect();
    let b = grammar_resolution_bound(&states, &rm, &grammar)?;
    if !b.respects_bound {
        return Err(mismatch("Observer visible reports exceeded grammar cardinality"));
    }
    if !b.pigeonhole_forced || b.collision_witness.is_none() {
        return Err(mismatch(
            "Pigeonhole collision was not found when |states| > |grammar|",
        ));
    }
    let obs: BTreeMap<String, Matrix> = [
        (s("identity"), vec![vec![rint(1), rint(0)], vec![rint(0), rint(1)]]),
        (s("zero"), vec![vec![rint(0), rint(0)], vec![rint(0), rint(0)]]),
    ]
    .into_iter()
    .collect();
    let order = observer_family_order(&obs)?;
    let id_zero = (s("identity"), s("zero"));
    let zero_id = (s("zero"), s("identity"));
    if !order.contains(&id_zero) || order.contains(&zero_id) {
        return Err(mismatch(
            "Observer preorder failed: expected identity <= zero and not zero <= identity",
        ));
    }
    Ok(report([
        ("chapter", Value::from(10i64)),
        ("grammar_resolution_bounded", Value::from(true)),
        ("pigeonhole_collision_witnessed", Value::from(true)),
        ("observer_kernel_order_verified", Value::from(true)),
    ]))
}
