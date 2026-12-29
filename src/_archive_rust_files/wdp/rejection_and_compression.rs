//! Rejection-rule reuse across tasks, clipped signed counts and the horizon
//! collision, 9-element bijections, and a stuttered process.
//!
//! Port of `code/python/src/wdp/rejection_and_compression.py` (reconstructed from the
//! Python).
//!
//! Change from the Python: `verify_stuttered_process_not_state_minimal` returned
//! `3 > 2` on two literals, and its comment claimed both processes emit A, B, A, B.
//! They do not: the stuttered process A1 -> A2 -> B emits A, A, B, A, A, B. This port
//! builds both processes, checks that their traces agree after collapsing repeated
//! symbols, and computes each process's bisimulation quotient by partition refinement.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use super::chapters::ch03_symmetry_retention::partition_refinement_congruence;
use super::core_types::{invalid, Outcome};

/// Whether `image_map` is a bijection of a 9-element set onto itself.
pub fn verify_9element_carrier_bijection(image_map: &BTreeMap<String, String>) -> bool {
    if image_map.len() != 9 {
        return false;
    }
    let domain: BTreeSet<&String> = image_map.keys().collect();
    let codomain: BTreeSet<&String> = image_map.values().collect();
    codomain.len() == 9 && domain == codomain
}

/// Accepted and rejected labels of one task.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RejectionTask {
    pub accepted: Vec<String>,
    pub rejected: Vec<String>,
}

/// Result of [`evaluate_rejection_rule_reuse`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleReuseReport {
    pub is_sound: bool,
    pub is_complete: bool,
    pub is_trapped: bool,
    pub false_rejections: Vec<String>,
    pub missed_rejections: Vec<String>,
}

/// Reusing "reject what the source rejected" on the target: sound iff it rejects
/// nothing the target accepts; complete iff it rejects everything the target rejects.
pub fn evaluate_rejection_rule_reuse(source: &RejectionTask, target: &RejectionTask) -> RuleReuseReport {
    let src_rej: BTreeSet<&String> = source.rejected.iter().collect();
    let tgt_acc: BTreeSet<&String> = target.accepted.iter().collect();
    let tgt_rej: BTreeSet<&String> = target.rejected.iter().collect();
    let false_rejections: Vec<String> = src_rej.intersection(&tgt_acc).map(|s| (*s).clone()).collect();
    let missed_rejections: Vec<String> = tgt_rej.difference(&src_rej).map(|s| (*s).clone()).collect();
    let is_sound = false_rejections.is_empty();
    let is_complete = missed_rejections.is_empty();
    RuleReuseReport {
        is_sound,
        is_complete,
        is_trapped: !is_sound || !is_complete,
        false_rejections,
        missed_rejections,
    }
}

/// Running sums of `history`, each clipped to [-h, h] before the next step.
pub fn reconstruct_clipped_signed_counts(history: &[i64], horizon_h: i64) -> Outcome<Vec<i64>> {
    if horizon_h < 0 {
        return Err(invalid(format!(
            "Horizon bound must be non-negative: {horizon_h}"
        )));
    }
    let h = horizon_h as i128;
    let mut running: i128 = 0;
    let mut out = Vec::with_capacity(history.len());
    for &step in history {
        running = (running + step as i128).clamp(-h, h);
        out.push(running as i64);
    }
    Ok(out)
}

/// min(c, h) for each count.
pub fn clipped_at(counts: &[i64], h: i64) -> Vec<i64> {
    counts.iter().map(|&c| c.min(h)).collect()
}

/// Result of [`detect_sharp_horizon_collision`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HorizonCollision {
    pub horizon_h: i64,
    pub collision_horizon: i64,
    pub counts_a: (i64, i64),
    pub counts_b: (i64, i64),
    pub cap_a: Vec<i64>,
    pub cap_b: Vec<i64>,
    pub distinct_counts: bool,
    pub caps_collide: bool,
    pub sharp_collision_confirmed: bool,
}

/// Count vectors (h, h+1) and (h+1, h) differ but have equal h-caps, at total 2h + 1.
pub fn detect_sharp_horizon_collision(h: i64) -> Outcome<HorizonCollision> {
    if h < 1 {
        return Err(invalid("Horizon h must be >= 1"));
    }
    let h1 = h
        .checked_add(1)
        .ok_or_else(|| invalid("Horizon h + 1 overflows"))?;
    let total = h
        .checked_add(h1)
        .ok_or_else(|| invalid("Horizon 2h + 1 overflows"))?;
    let (a, b) = ((h, h1), (h1, h));
    let cap_a = clipped_at(&[a.0, a.1], h);
    let cap_b = clipped_at(&[b.0, b.1], h);
    let distinct = a != b;
    let collide = cap_a == cap_b;
    Ok(HorizonCollision {
        horizon_h: h,
        collision_horizon: total,
        counts_a: a,
        counts_b: b,
        cap_a,
        cap_b,
        distinct_counts: distinct,
        caps_collide: collide,
        sharp_collision_confirmed: distinct && collide && total as i128 == 2 * h as i128 + 1,
    })
}

/// Result of [`verify_stuttered_process_not_state_minimal`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StutterReport {
    pub minimal_trace: String,
    pub stuttered_trace: String,
    pub destuttered_traces_agree: bool,
    pub minimal_quotient_states: usize,
    pub stuttered_quotient_states: usize,
    pub stuttered_needs_more_states: bool,
}

fn run_trace(step: &BTreeMap<i64, i64>, readout: &BTreeMap<i64, String>, start: i64, n: usize) -> String {
    let mut s = start;
    let mut out = String::new();
    for _ in 0..n {
        out.push_str(&readout[&s]);
        s = step[&s];
    }
    out
}

fn destutter(trace: &str) -> String {
    let mut out = String::new();
    for ch in trace.chars() {
        if out.chars().last() != Some(ch) {
            out.push(ch);
        }
    }
    out
}

/// The oscillator A <-> B (2 states) and the stuttered cycle A1 -> A2 -> B -> A1
/// (readouts A, A, B). Checks that 12 stuttered steps and 8 oscillator steps give the
/// same trace after collapsing repeats, and counts each process's states up to strict
/// (non-stuttering) bisimulation: A1 and A2 are not merged, so 3 against 2.
pub fn verify_stuttered_process_not_state_minimal() -> Outcome<StutterReport> {
    let min_step: BTreeMap<i64, i64> = [(0, 1), (1, 0)].into_iter().collect();
    let min_read: BTreeMap<i64, String> = [(0, "A".to_owned()), (1, "B".to_owned())].into_iter().collect();
    let st_step: BTreeMap<i64, i64> = [(0, 1), (1, 2), (2, 0)].into_iter().collect();
    let st_read: BTreeMap<i64, String> =
        [(0, "A".to_owned()), (1, "A".to_owned()), (2, "B".to_owned())].into_iter().collect();
    let minimal_trace = run_trace(&min_step, &min_read, 0, 8);
    let stuttered_trace = run_trace(&st_step, &st_read, 0, 12);
    let agree = destutter(&minimal_trace) == destutter(&stuttered_trace);
    let mk = |step: &BTreeMap<i64, i64>| -> BTreeMap<String, BTreeMap<i64, i64>> {
        [("step".to_owned(), step.clone())].into_iter().collect()
    };
    let q_min = partition_refinement_congruence(&[0, 1], &mk(&min_step), &min_read)?;
    let q_st = partition_refinement_congruence(&[0, 1, 2], &mk(&st_step), &st_read)?;
    Ok(StutterReport {
        destuttered_traces_agree: agree,
        minimal_quotient_states: q_min.len(),
        stuttered_quotient_states: q_st.len(),
        stuttered_needs_more_states: q_st.len() > q_min.len(),
        minimal_trace,
        stuttered_trace,
    })
}
