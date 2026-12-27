//! Mirrors `AlephCore.Dual.Words` and `AlephCore.Dual.Cycle` (`1.0.Core.lean`).

use crate::fence::AuthorityEffect;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Op {
    Up,
    Down,
}

/// Exact port of `AlephCore.Dual.Words.push`.
pub fn push(op: Op, nf: (usize, usize)) -> (usize, usize) {
    match (op, nf) {
        (Op::Up, (m, n)) => (m + 1, n),
        (Op::Down, (0, n)) => (0, n + 1),
        (Op::Down, (m, n)) => (m - 1, n),
    }
}

/// Exact port of `AlephCore.Dual.Words.norm` (`w.foldr push (0, 0)`).
pub fn words_norm(w: &[Op]) -> (usize, usize) {
    w.iter().rev().fold((0, 0), |acc, &op| push(op, acc))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GluingReceipt {
    pub local_green: bool,
    pub global_boundary: i64,
    pub globally_green: bool,
    pub authority: AuthorityEffect,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CycleVerdict {
    pub period: i64,
    pub receipt: GluingReceipt,
    pub d0_of_f: Option<[i64; 3]>,
    pub d0_twice_of_f: Option<[i64; 3]>,
}

pub fn cycle_d0(f: [i64; 3]) -> [i64; 3] {
    [f[1] - f[0], f[2] - f[1], f[0] - f[2]]
}

pub fn cycle_d0_twice(f: [i64; 3]) -> [i64; 3] {
    let d = cycle_d0(f);
    [2 * d[0], 2 * d[1], 2 * d[2]]
}

pub fn cycle_period(g: [i64; 3]) -> i64 {
    g[0] + g[1] + g[2]
}

pub fn certify_gluing(g: [i64; 3]) -> GluingReceipt {
    let p = cycle_period(g);
    GluingReceipt {
        local_green: true,
        global_boundary: p,
        globally_green: p == 0,
        authority: AuthorityEffect::None,
    }
}

pub fn check_cycle(g: [i64; 3], f: Option<[i64; 3]>) -> CycleVerdict {
    CycleVerdict {
        period: cycle_period(g),
        receipt: certify_gluing(g),
        d0_of_f: f.map(cycle_d0),
        d0_twice_of_f: f.map(cycle_d0_twice),
    }
}

