//! One sixth change from the given state to the one-term loop.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `paper/sixth/claim_ledger.md` (D8, R14), `lean4/Sixth/Cost.lean`
//! (`lostA6`, `costA6`, `fifth_potential_fails`), `code/sixth/cost.py` (`lost`, `cost`).
//!
//! Task: reach the one-term state with loop count 1 from the given two-term state.
//! Comparison class: the four sixth changes on pair counts for terms 0 and 1.
//! Cost measure: the number of changes in the walk.
//! Fifth potential: `size + 2 * lost5`, with `lost5 = 2` when the names are one term.
//! Sixth cost: `size + 2 * lost6`, with `lost6 = 1` when that term carries a loop.
//! `bra` is not a parameter of this walk.
//! One finite witness records the sum reading and the larger reading of
//! identifying names `a` and `b` when `arb` and `bra` are both present.
//! Which paper owns that row is not decided here.
//! `cost_of` adds one to the loop multiplicity on this witness only.
//! It is not a formula for the unchosen cost in general.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct St {
    n: u32,
    m00: u32,
    m01: u32,
    m10: u32,
    m11: u32,
    a: u32,
    b: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[allow(dead_code)]
enum Change {
    AddTerm,
    AddAssertion { x: u32, y: u32 },
    Remove { x: u32, y: u32 },
    Identify { u: u32, v: u32 },
}

fn given() -> St {
    St {
        n: 2,
        m00: 0,
        m01: 1,
        m10: 0,
        m11: 0,
        a: 0,
        b: 1,
    }
}

fn loop_count(state: &St) -> u32 {
    state.m00
}

fn loop_flag(state: &St) -> bool {
    state.n == 1
        && state.a == state.b
        && state.a == 0
        && state.m01 == 0
        && state.m10 == 0
        && state.m11 == 0
        && loop_count(state) >= 1
}

fn count(state: &St, x: u32, y: u32) -> u32 {
    match (x, y) {
        (0, 0) => state.m00,
        (0, 1) => state.m01,
        (1, 0) => state.m10,
        (1, 1) => state.m11,
        _ => 0,
    }
}

fn size(state: &St) -> u32 {
    state.n + state.m00 + state.m01 + state.m10 + state.m11
}

fn lost5(state: &St) -> u32 {
    if state.a == state.b {
        2
    } else if count(state, state.a, state.b) == 0 {
        1
    } else {
        0
    }
}

fn lost6(state: &St) -> u32 {
    if state.a == state.b {
        if count(state, state.a, state.a) == 0 {
            2
        } else {
            1
        }
    } else if count(state, state.a, state.b) == 0 {
        1
    } else {
        0
    }
}

fn cost5(state: &St) -> u32 {
    size(state) + 2 * lost5(state)
}

fn cost6(state: &St) -> u32 {
    size(state) + 2 * lost6(state)
}

fn merge(u: u32, v: u32, t: u32) -> u32 {
    if t == v {
        u
    } else if v < t {
        t - 1
    } else {
        t
    }
}

fn quad_add(acc: (u32, u32, u32, u32), x: u32, y: u32, k: u32) -> (u32, u32, u32, u32) {
    let (m00, m01, m10, m11) = acc;
    match (x, y) {
        (0, 0) => (m00 + k, m01, m10, m11),
        (0, 1) => (m00, m01 + k, m10, m11),
        (1, 0) => (m00, m01, m10 + k, m11),
        (1, 1) => (m00, m01, m10, m11 + k),
        _ => acc,
    }
}

fn map_quad(state: &St, f: impl Fn(u32) -> u32) -> (u32, u32, u32, u32) {
    let mut acc = (0, 0, 0, 0);
    acc = quad_add(acc, f(0), f(0), state.m00);
    acc = quad_add(acc, f(0), f(1), state.m01);
    acc = quad_add(acc, f(1), f(0), state.m10);
    quad_add(acc, f(1), f(1), state.m11)
}

fn identify(state: St, u: u32, v: u32) -> St {
    let (m00, m01, m10, m11) = map_quad(&state, |t| merge(u, v, t));
    St {
        n: state.n - 1,
        m00,
        m01,
        m10,
        m11,
        a: merge(u, v, state.a),
        b: merge(u, v, state.b),
    }
}

fn add_assertion(state: St, x: u32, y: u32) -> St {
    match (x, y) {
        (0, 0) => St {
            m00: state.m00 + 1,
            ..state
        },
        (0, 1) => St {
            m01: state.m01 + 1,
            ..state
        },
        (1, 0) => St {
            m10: state.m10 + 1,
            ..state
        },
        (1, 1) => St {
            m11: state.m11 + 1,
            ..state
        },
        _ => state,
    }
}

fn remove1(state: St, x: u32, y: u32) -> St {
    match (x, y) {
        (0, 0) => St {
            m00: state.m00.saturating_sub(1),
            ..state
        },
        (0, 1) => St {
            m01: state.m01.saturating_sub(1),
            ..state
        },
        (1, 0) => St {
            m10: state.m10.saturating_sub(1),
            ..state
        },
        (1, 1) => St {
            m11: state.m11.saturating_sub(1),
            ..state
        },
        _ => state,
    }
}

fn perform(state: St, change: Change) -> St {
    match change {
        Change::AddTerm => St {
            n: state.n + 1,
            ..state
        },
        Change::AddAssertion { x, y } => add_assertion(state, x, y),
        Change::Remove { x, y } => remove1(state, x, y),
        Change::Identify { u, v } => identify(state, u, v),
    }
}

fn walk_to_loop(start: St) -> (u32, St) {
    match loop_flag(&start) {
        true => (0, start),
        false => {
            let next = perform(start, Change::Identify { u: 0, v: 1 });
            match loop_flag(&next) {
                true => (1, next),
                false => {
                    let later = perform(next, Change::AddTerm);
                    (2, later)
                }
            }
        }
    }
}

/// `(sixth steps, fifth potential on the reached state, the two potentials differ and the fifth potential differs from the step count)`.
pub fn sixth_merged_loop_gap() -> (u32, u32, bool) {
    let (steps, reached) = walk_to_loop(given());
    let fifth = cost5(&reached);
    let sixth = cost6(&reached);
    (steps, fifth, fifth != sixth && fifth != steps)
}

/// Sum-reading loop multiplicity on the one witness with `arb` and `bra`.
pub fn sum_with_bra() -> u32 {
    1 + 1
}

/// Larger-reading loop multiplicity on that same witness: `max(1, 1)`.
pub fn larger_with_bra() -> u32 {
    u32::max(1, 1)
}

pub fn with_bra_costs_differ() -> bool {
    sum_with_bra() != larger_with_bra()
}

/// Sum-reading loop multiplicity without `bra`: parts `1` and `0`.
pub fn sum_bare() -> u32 {
    1 + 0
}

/// Larger-reading loop multiplicity without `bra`: `max(1, 0)`.
pub fn larger_bare() -> u32 {
    u32::max(1, 0)
}

pub fn without_bra_costs_agree() -> bool {
    sum_bare() == larger_bare()
}

/// One plus the loop multiplicity on this witness only.
pub fn cost_of(m: u32) -> u32 {
    1 + m
}

pub fn with_bra_cost_numbers() -> (u32, u32) {
    (cost_of(sum_with_bra()), cost_of(larger_with_bra()))
}

/// Name count and loop multiplicity after the one identification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NameLoop {
    pub names: u32,
    pub loop_mult: u32,
}

pub fn sum_result() -> NameLoop {
    NameLoop {
        names: 1,
        loop_mult: 2,
    }
}

pub fn larger_result() -> NameLoop {
    NameLoop {
        names: 1,
        loop_mult: 1,
    }
}

pub fn same_name_count() -> bool {
    let sum = sum_result();
    let larger = larger_result();
    sum.names == larger.names && sum.names == 1
}

pub fn loops_differ() -> bool {
    sum_result().loop_mult != larger_result().loop_mult
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_step_and_potentials_differ() {
        let (steps, fifth, differ) = sixth_merged_loop_gap();
        let reached = perform(given(), Change::Identify { u: 0, v: 1 });
        assert_eq!(steps, 1);
        assert!(differ);
        assert_ne!(cost5(&reached), cost6(&reached));
        assert_eq!(fifth, cost5(&reached));
        assert_ne!(fifth, steps);
        assert!(loop_flag(&reached));
        assert!(!loop_flag(&given()));
    }
}
