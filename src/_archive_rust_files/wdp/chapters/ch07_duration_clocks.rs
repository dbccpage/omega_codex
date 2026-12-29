//! Chapter 7: additive path durations and path independence under an exact potential.
//!
//! Port of `ch07_duration_clocks.py` (reconstructed from the Python). Python's
//! `check_exact_path_independence` computed `p_end - p_start` twice and compared the
//! two copies, never reading the paths. This port sums t(v_{i+1}) - t(v_i) along each
//! path and compares the sums; for a potential the sums telescope, so the check
//! detects missing vertices and mismatched endpoints but cannot fail otherwise.
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use num_traits::{Signed, Zero};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, rat, rint, Outcome, Rat, Value};

/// Sum of nonnegative step durations; refuses a negative step.
pub fn duration_sum(durations: &[Rat]) -> Outcome<Rat> {
    let mut total = Rat::zero();
    for d in durations {
        if d.is_negative() {
            return Err(invalid(format!("Step duration must be non-negative: {d}")));
        }
        total += d;
    }
    Ok(total)
}

fn path_duration(potential: &BTreeMap<i64, Rat>, path: &[i64]) -> Outcome<Rat> {
    let t = |v: &i64| {
        potential
            .get(v)
            .ok_or_else(|| invalid(format!("Vertex {v} has no potential")))
    };
    let mut total = Rat::zero();
    for w in path.windows(2) {
        total += t(&w[1])? - t(&w[0])?;
    }
    Ok(total)
}

/// Compares the d0 t durations of two non-empty paths with common endpoints.
pub fn check_exact_path_independence(
    potential: &BTreeMap<i64, Rat>,
    path1: &[i64],
    path2: &[i64],
) -> Outcome<bool> {
    if path1.is_empty() || path2.is_empty() {
        return Err(invalid("Paths must be non-empty"));
    }
    if path1[0] != path2[0] || path1.last() != path2.last() {
        return Err(invalid("Paths must share initial and final endpoints"));
    }
    Ok(path_duration(potential, path1)? == path_duration(potential, path2)?)
}

/// Worst-case clock drift budget: the sum of nonnegative edge budgets.
pub fn clock_error_budget_accumulation(edge_budgets: &[Rat]) -> Outcome<Rat> {
    duration_sum(edge_budgets)
}

/// (1/2, 3/4, 1/4) sums to 3/2; paths 0-1-3 and 0-2-3 agree under t(v) = v.
pub fn evaluate_ch07() -> Outcome<ChapterReport> {
    let tot = duration_sum(&[rat(1, 2), rat(3, 4), rat(1, 4)])?;
    if tot != rat(3, 2) {
        return Err(mismatch(format!(
            "Path duration sum mismatch: expected 3/2, got {tot}"
        )));
    }
    let pot: BTreeMap<i64, Rat> = (0..4).map(|v| (v, rint(v))).collect();
    if !check_exact_path_independence(&pot, &[0, 1, 3], &[0, 2, 3])? {
        return Err(mismatch("Exact path independence failed"));
    }
    Ok(report([
        ("chapter", Value::from(7i64)),
        ("path_duration_additive", Value::from(true)),
        ("exact_potential_path_independent", Value::from(true)),
        ("accumulated_duration", Value::from(tot)),
    ]))
}
