//! Two orders of three additions on a finite carrier.
//! `addedCount` is `(terms + assertions) - (2 + 1)`, the same difference as
//! `h3_accounts::added_count`. The assertion in the triple mentions only terms
//! already present.

use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct St {
    pub t0: bool,
    pub t1: bool,
    pub t2: bool,
    pub t3: bool,
    pub a01: bool,
    pub a10: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Move {
    AddTerm2,
    AddTerm3,
    AddA10,
    RemoveArb,
    Identify,
}

pub fn given() -> St {
    St { t0: true, t1: true, t2: false, t3: false, a01: true, a10: false }
}

fn bit(b: bool) -> i64 {
    if b { 1 } else { 0 }
}

pub fn term_count(s: St) -> i64 {
    bit(s.t0) + bit(s.t1) + bit(s.t2) + bit(s.t3)
}

pub fn assertion_count(s: St) -> i64 {
    bit(s.a01) + bit(s.a10)
}

pub fn added_count_of(s: St) -> i64 {
    (term_count(s) + assertion_count(s)) - (2 + 1)
}

pub fn apply(s: St, m: Move) -> St {
    match m {
        Move::AddTerm2 => St { t2: true, ..s },
        Move::AddTerm3 => St { t3: true, ..s },
        Move::AddA10 => St { a10: true, ..s },
        Move::RemoveArb => St { a01: false, ..s },
        Move::Identify => St {
            t0: s.t0 || s.t1,
            t1: false,
            a01: false,
            a10: false,
            ..s
        },
    }
}

pub fn run(mut s: St, moves: &[Move]) -> St {
    for m in moves {
        s = apply(s, *m);
    }
    s
}

pub fn order_a() -> [Move; 3] {
    [Move::AddTerm2, Move::AddTerm3, Move::AddA10]
}

pub fn order_b() -> [Move; 3] {
    [Move::AddA10, Move::AddTerm3, Move::AddTerm2]
}

pub fn added_end() -> St {
    St { t0: true, t1: true, t2: true, t3: true, a01: true, a10: true }
}

pub fn double_path_agrees() -> bool {
    let a = run(given(), &order_a());
    let b = run(given(), &order_b());
    a == b && a == added_end() && added_count_of(a) == added_count_of(b) && added_count_of(a) == 3
}

pub struct OrderCensus {
    pub end_states: usize,
    pub added: i64,
    pub same_added: bool,
}

pub fn bfs_order_census() -> OrderCensus {
    let moves = [Move::AddTerm2, Move::AddTerm3, Move::AddA10];
    let mut queue = VecDeque::new();
    let mut seen = BTreeSet::new();
    queue.push_back((given(), 0u8));
    seen.insert((given(), 0u8));
    let mut ends = BTreeSet::new();
    while let Some((s, mask)) = queue.pop_front() {
        if mask == 0b111 {
            ends.insert(s);
            continue;
        }
        for (i, m) in moves.iter().enumerate() {
            let bit_mask = 1u8 << i;
            if mask & bit_mask == 0 {
                let next = (apply(s, *m), mask | bit_mask);
                if seen.insert(next) {
                    queue.push_back(next);
                }
            }
        }
    }
    let added_values: BTreeSet<i64> = ends.iter().copied().map(added_count_of).collect();
    OrderCensus {
        end_states: ends.len(),
        added: added_values.iter().copied().next().unwrap_or(0),
        same_added: added_values.len() == 1,
    }
}

pub fn additions_diverge() -> bool {
    let cleared = apply(given(), Move::RemoveArb);
    let one_term = apply(cleared, Move::Identify);
    let round_cleared = 1i64;
    let round_one = 2i64;
    added_count_of(cleared) == -1
        && added_count_of(one_term) == -2
        && added_count_of(one_term) < added_count_of(cleared)
        && round_cleared < round_one
        && run(given(), &[Move::RemoveArb]) == cleared
        && run(given(), &[Move::RemoveArb, Move::Identify]) == one_term
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_orders_meet_on_one_state_and_one_added_count() {
        assert!(double_path_agrees());
    }

    #[test]
    fn bfs_of_the_six_orders_is_one_end_state() {
        let census = bfs_order_census();
        assert_eq!(census.end_states, 1);
        assert_eq!(census.added, 3);
        assert!(census.same_added);
    }

    #[test]
    fn additions_diverge_from_the_round() {
        assert!(additions_diverge());
    }
}
