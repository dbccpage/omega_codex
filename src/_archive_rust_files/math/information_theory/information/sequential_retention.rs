//! DER-11010. Sequential retention: a summary of a record that is read later together with
//! a second report.
//!
//! Lean module mirrored: `WitnessedDifference.SequentialRetention`
//! (`fm/lean/Math/WitnessedDifference/SequentialRetention.lean`): `JointlyDetermined`, `Adequate`,
//! `Conflict`, `Proper`, `adequate_iff_proper`, `jointlyDetermined_iff_no_loop`,
//! `identity_adequate_iff`, `adequate_jointlyDetermined`, `adequate_of_factor`, `lookup`,
//! `lookup_decodes`, `adequate_of_decoder`, `adequate_iff_decoder`, `one_shot`, and the
//! fixtures `bits2`, `diag3`, `penta`.
//!
//! Legacy source: new, no legacy Rust source. The statement comes from the Omega Engine
//! synthesis of 2026-11-16 (document 01, section 3.3, Theorem F4).
//!
//! Minimum (task, comparison class, cost measure). Task: answer the query on every listed
//! state from the summary of the record together with the later report. Comparison class:
//! every summary of the record into at most `c` values, read by any decoder. Cost measure:
//! the number `c` of summary values; the decoder table is not priced. `least_summary` finds
//! the least `c` by exhaustive search and `chromatic_number` computes the chromatic number of
//! the conflict graph; the test compares the two.
//!
//! A mechanised mirror on finite instances, not a proof.

/// One listed state: the record held now, the report that arrives later, the query value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct State {
    pub record: u32,
    pub later: u32,
    pub query: u32,
}

/// Lean `JointlyDetermined`: equal record and equal later report give equal query values.
pub fn jointly_determined(xs: &[State]) -> bool {
    xs.iter().all(|x| {
        xs.iter().all(|y| !(x.record == y.record && x.later == y.later) || x.query == y.query)
    })
}

/// Lean `Adequate`: equal summary and equal later report give equal query values.
pub fn adequate(xs: &[State], tau: &dyn Fn(u32) -> u32) -> bool {
    xs.iter().all(|x| {
        xs.iter()
            .all(|y| !(tau(x.record) == tau(y.record) && x.later == y.later) || x.query == y.query)
    })
}

/// Lean `Conflict`: two listed states with records `b` and `c`, equal later reports and
/// different query values.
pub fn conflict(xs: &[State], b: u32, c: u32) -> bool {
    xs.iter().any(|x| {
        xs.iter()
            .any(|y| x.record == b && y.record == c && x.later == y.later && x.query != y.query)
    })
}

/// The record values that occur, in order of first occurrence.
pub fn record_values(xs: &[State]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    for x in xs {
        if !out.contains(&x.record) {
            out.push(x.record);
        }
    }
    out
}

/// Lean `Proper`: the summary separates the two ends of every conflict. Only record values
/// that occur can be ends of a conflict.
pub fn proper(xs: &[State], tau: &dyn Fn(u32) -> u32) -> bool {
    let vals = record_values(xs);
    vals.iter().all(|&b| vals.iter().all(|&c| !conflict(xs, b, c) || tau(b) != tau(c)))
}

/// Some record value conflicts with itself.
pub fn has_loop(xs: &[State]) -> bool {
    record_values(xs).iter().any(|&b| conflict(xs, b, b))
}

/// Lean `lookup`: the query value of the first listed state with this summary and this later
/// report.
pub fn lookup(xs: &[State], tau: &dyn Fn(u32) -> u32, z: u32, g: u32) -> Option<u32> {
    xs.iter().find(|x| tau(x.record) == z && x.later == g).map(|x| x.query)
}

/// Every assignment of one of `c` values to each of the `n` record values, as a table indexed
/// by position in `record_values`.
fn tables(n: usize, c: u32) -> Vec<Vec<u32>> {
    let mut out: Vec<Vec<u32>> = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::new();
        for t in &out {
            for v in 0..c {
                let mut u = t.clone();
                u.push(v);
                next.push(u);
            }
        }
        out = next;
    }
    out
}

/// The summary given by a table over `record_values`; a record value that does not occur is
/// sent to 0.
pub fn table_summary(vals: &[u32], table: &[u32], b: u32) -> u32 {
    match vals.iter().position(|&v| v == b) {
        Some(i) => table[i],
        None => 0,
    }
}

/// The least number of summary values for which some summary is adequate, by search over
/// every summary of the occurring record values. `None` when no summary is adequate.
pub fn least_summary(xs: &[State]) -> Option<u32> {
    let vals = record_values(xs);
    if vals.is_empty() {
        return Some(0);
    }
    for c in 1..=(vals.len() as u32) {
        for t in tables(vals.len(), c) {
            if adequate(xs, &|b| table_summary(&vals, &t, b)) {
                return Some(c);
            }
        }
    }
    None
}

/// The chromatic number of the conflict graph on the occurring record values, by search over
/// every colouring. `None` when a record value conflicts with itself.
pub fn chromatic_number(xs: &[State]) -> Option<u32> {
    let vals = record_values(xs);
    if vals.is_empty() {
        return Some(0);
    }
    if has_loop(xs) {
        return None;
    }
    let edges: Vec<(usize, usize)> = (0..vals.len())
        .flat_map(|i| (0..vals.len()).map(move |j| (i, j)))
        .filter(|&(i, j)| i < j && (conflict(xs, vals[i], vals[j]) || conflict(xs, vals[j], vals[i])))
        .collect();
    for c in 1..=(vals.len() as u32) {
        for t in tables(vals.len(), c) {
            if edges.iter().all(|&(i, j)| t[i] != t[j]) {
                return Some(c);
            }
        }
    }
    None
}

/// Lean `bits2` with `parity`: record the first bit, later report the second, query the xor.
pub fn parity_fixture() -> Vec<State> {
    let mut out = Vec::new();
    for a in 0..2u32 {
        for b in 0..2u32 {
            out.push(State { record: a, later: b, query: a ^ b });
        }
    }
    out
}

/// Lean `diag3`: the later report repeats the record and the query is the record.
pub fn repeat_fixture() -> Vec<State> {
    (0..3u32).map(|x| State { record: x, later: x, query: x }).collect()
}

/// Lean `penta`: `x` in `Fin 5`, later report `x` or `x + 1`, query `x`.
pub fn pentagon_fixture() -> Vec<State> {
    let mut out = Vec::new();
    for x in 0..5u32 {
        out.push(State { record: x, later: x, query: x });
        out.push(State { record: x, later: (x + 1) % 5, query: x });
    }
    out
}

/// Minimum number of observed summary values if the later report may be any report
/// jointly determining the query with the record (OWE-9010). Each mixed fibre needs
/// its own code. Pure fibres with the same query share one code.
pub fn least_universal_summary(xs: &[State]) -> usize {
    use std::collections::{BTreeMap, BTreeSet};
    let mut fibres = BTreeMap::new();
    for state in xs {
        let query = fibres.entry(state.record).or_insert(Some(state.query));
        if *query != Some(state.query) {
            *query = None;
        }
    }
    let mixed = fibres.values().filter(|q| q.is_none()).count();
    let pure_values: BTreeSet<_> = fibres.values().filter_map(|q| *q).collect();
    mixed + pure_values.len()
}
