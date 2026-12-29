//! Chapter 11: critical-context witnesses and the declared cycle patch cost.
//!
//! Port of `ch11_intersubjective_descent.py` (reconstructed from the Python).
//! `cycle_patch_max_cost` returns the declared closed form (m-1)/m |c|; nothing here
//! derives it. It is not the L1 quotient Phi1: for unit weights on an m-cycle with
//! circulation c, `exact_quotient_l1` gives |c| (checked in the port tests).
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use num_traits::Signed;

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, rat, rint, Outcome, Rat, Value};

/// Pairs x < y (in list order) equal under the first context but separated by some
/// later context; the first separating context is reported. A missing profile entry
/// counts as `None`, as Python's `dict.get` did.
pub fn critical_context_witnesses(
    states: &[i64],
    contexts: &[String],
    profile: &BTreeMap<(String, i64), String>,
) -> Vec<(i64, i64, String)> {
    let base = contexts.first().cloned().unwrap_or_else(|| "base".to_owned());
    let get = |c: &String, x: i64| profile.get(&(c.clone(), x));
    let mut out = Vec::new();
    for (i, &x) in states.iter().enumerate() {
        for &y in &states[i + 1..] {
            if get(&base, x) == get(&base, y) {
                if let Some(c) = contexts.iter().skip(1).find(|c| get(c, x) != get(c, y)) {
                    out.push((x, y, c.clone()));
                }
            }
        }
    }
    out
}

/// The declared value (m - 1)/m |c| for m >= 3.
pub fn cycle_patch_max_cost(m: i64, c: &Rat) -> Outcome<Rat> {
    if m < 3 {
        return Err(invalid("Cycle must have length at least 3"));
    }
    Ok(rat(m - 1, m) * c.abs())
}

/// Closed form at (3, 1) and (4, 2), and the witness (0, 1, C1).
pub fn evaluate_ch11() -> Outcome<ChapterReport> {
    let c3 = cycle_patch_max_cost(3, &rint(1))?;
    if c3 != rat(2, 3) {
        return Err(mismatch(format!("3-cycle patch defect mismatch: got {c3}")));
    }
    let c4 = cycle_patch_max_cost(4, &rint(2))?;
    if c4 != rat(3, 2) {
        return Err(mismatch(format!("4-cycle patch defect mismatch: got {c4}")));
    }
    let ctx = vec!["C0".to_owned(), "C1".to_owned()];
    let profile: BTreeMap<(String, i64), String> = [
        ("C0", 0, "a"),
        ("C0", 1, "a"),
        ("C0", 2, "b"),
        ("C1", 0, "left"),
        ("C1", 1, "right"),
        ("C1", 2, "neutral"),
    ]
    .iter()
    .map(|(c, x, v)| (((*c).to_owned(), *x), (*v).to_owned()))
    .collect();
    let w = critical_context_witnesses(&[0, 1, 2], &ctx, &profile);
    if !w.contains(&(0, 1, "C1".to_owned())) {
        return Err(mismatch("Critical context witness (0, 1, 'C1') not found"));
    }
    Ok(report([
        ("chapter", Value::from(11i64)),
        ("cycle_patch_cost_m3", Value::from(c3)),
        ("cycle_patch_cost_m4", Value::from(c4)),
        ("critical_context_witness_found", Value::from(true)),
    ]))
}
