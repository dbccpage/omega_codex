//! Two acts on a finite tagged state, plus one concrete rename.
//!
//! Pin `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Task: reach the admitted one-term tag from the empty unadmitted tag.
//! Comparison class: the four changes, each landing unadmitted, and the separate record act.
//! Cost measure: the number of acts. The breadth-first length is that cost.
//! The unadmitted one-term tag costs 1. The admitted one-term tag costs 2.
//! The admission field is one bit. It is not a recorded-pair count.
//!
//! The explicit act list is `[AddTerm, Record]`. The breadth-first walk is a second reading
//! of the same finite tag. A pass of this file is not a stand-in for the Lean module.

use std::collections::{HashSet, VecDeque};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Admission {
    Not,
    Yes,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Kind {
    AddTerm,
    AddAssertion,
    Remove,
    Identify,
    Record,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Tagged {
    n: u8,
    r_mark: u8,
    s_mark: u8,
    admission: Admission,
}

const KINDS: [Kind; 5] = [
    Kind::AddTerm,
    Kind::AddAssertion,
    Kind::Remove,
    Kind::Identify,
    Kind::Record,
];

fn start() -> Tagged {
    Tagged { n: 0, r_mark: 0, s_mark: 0, admission: Admission::Not }
}

fn one_plain() -> Tagged {
    Tagged { n: 1, r_mark: 0, s_mark: 0, admission: Admission::Not }
}

fn one_admitted() -> Tagged {
    Tagged { n: 1, r_mark: 0, s_mark: 0, admission: Admission::Yes }
}

fn concrete() -> Tagged {
    Tagged { n: 1, r_mark: 1, s_mark: 0, admission: Admission::Yes }
}

fn swap(state: Tagged) -> Tagged {
    Tagged {
        n: state.n,
        r_mark: state.s_mark,
        s_mark: state.r_mark,
        admission: state.admission,
    }
}

fn step(state: Tagged, kind: Kind) -> Tagged {
    match kind {
        Kind::AddTerm => Tagged { n: state.n + 1, admission: Admission::Not, ..state },
        Kind::AddAssertion => Tagged { admission: Admission::Not, ..state },
        Kind::Remove => Tagged { admission: Admission::Not, ..state },
        Kind::Identify => Tagged {
            n: state.n.saturating_sub(1),
            admission: Admission::Not,
            ..state
        },
        Kind::Record => Tagged { admission: Admission::Yes, ..state },
    }
}

fn run(mut state: Tagged, kinds: &[Kind]) -> Tagged {
    for kind in kinds {
        state = step(state, *kind);
    }
    state
}

fn shortest_path(goal: Tagged) -> Option<Vec<Kind>> {
    let origin = start();
    let mut queue = VecDeque::new();
    let mut seen = HashSet::new();
    queue.push_back((origin, Vec::new()));
    seen.insert(origin);
    while let Some((state, path)) = queue.pop_front() {
        if state == goal {
            return Some(path);
        }
        if path.len() >= 4 {
            continue;
        }
        for kind in KINDS {
            let next = step(state, kind);
            if seen.insert(next) {
                let mut longer = path.clone();
                longer.push(kind);
                queue.push_back((next, longer));
            }
        }
    }
    None
}

pub fn two_acts_reach_admitted() -> bool {
    run(start(), &[Kind::AddTerm, Kind::Record]) == one_admitted()
}

pub fn one_act_does_not_reach() -> bool {
    KINDS.iter().all(|kind| run(start(), &[*kind]) != one_admitted())
}

pub fn unadmitted_one_act() -> bool {
    run(start(), &[Kind::AddTerm]) == one_plain()
}

pub fn shortest_act_count() -> Option<usize> {
    shortest_path(one_admitted()).map(|path| path.len())
}

pub fn shortest_unadmitted_count() -> Option<usize> {
    shortest_path(one_plain()).map(|path| path.len())
}

pub fn swap_leaves_admitted_flag() -> bool {
    let swapped = swap(concrete());
    swapped.admission == concrete().admission
        && swapped.admission == Admission::Yes
        && swapped.r_mark == 0
        && swapped.s_mark == 1
        && swapped.n == concrete().n
}

pub fn swap_commutes_with_steps() -> bool {
    let samples = [
        start(),
        one_plain(),
        one_admitted(),
        concrete(),
        Tagged { n: 2, r_mark: 1, s_mark: 0, admission: Admission::Not },
    ];
    samples.iter().all(|state| {
        KINDS
            .iter()
            .all(|kind| step(swap(*state), *kind) == swap(step(*state, *kind)))
    })
}

pub fn rename_on_concrete() -> bool {
    swap_leaves_admitted_flag() && swap_commutes_with_steps()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn two_acts_match_the_breadth_first_walk() {
        assert!(two_acts_reach_admitted());
        assert!(one_act_does_not_reach());
        assert!(unadmitted_one_act());
        assert_eq!(shortest_path(one_admitted()), Some(vec![Kind::AddTerm, Kind::Record]));
        assert_eq!(shortest_act_count(), Some(2));
        assert_eq!(shortest_path(one_plain()), Some(vec![Kind::AddTerm]));
        assert_eq!(shortest_unadmitted_count(), Some(1));
        assert!(rename_on_concrete());
    }
}
