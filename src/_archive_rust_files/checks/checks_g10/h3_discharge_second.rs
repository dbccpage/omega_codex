//! Finite account of one second-seed swap.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `code/second/reach.py`, `code/second/cost.py`,
//! `lean4/Second/Rename.lean`, `lean4/Second/Cost.lean`.
//!
//! The bound-3 carrying pair search stays in `h3_close_base_second`.
//! This module calls that function and checks one transposition on one edge.

use crate::h3_close_base_second;

pub fn discharge_second() {
    h3_close_base_second::second_carrying_pair_search_matches_pin();
}

fn swap01(x: u8) -> u8 {
    if x == 0 {
        1
    } else if x == 1 {
        0
    } else {
        x
    }
}

struct Mini {
    terms: Vec<u8>,
    asserts: Vec<(u8, u8)>,
    a: u8,
    b: u8,
}

fn size(s: &Mini) -> usize {
    s.terms.len() + s.asserts.len()
}

fn rename01(s: &Mini) -> Mini {
    Mini {
        terms: s.terms.iter().copied().map(swap01).collect(),
        asserts: s
            .asserts
            .iter()
            .copied()
            .map(|(x, y)| (swap01(x), swap01(y)))
            .collect(),
        a: swap01(s.a),
        b: swap01(s.b),
    }
}

fn step(s: &Mini) -> Mini {
    let mut asserts = Vec::with_capacity(s.asserts.len() + 1);
    asserts.push((s.b, s.a));
    asserts.extend(s.asserts.iter().copied());
    Mini {
        terms: s.terms.clone(),
        asserts,
        a: s.a,
        b: s.b,
    }
}

fn same(left: &Mini, right: &Mini) -> bool {
    left.terms == right.terms
        && left.asserts == right.asserts
        && left.a == right.a
        && left.b == right.b
}

fn concrete() -> Mini {
    Mini {
        terms: vec![0, 1],
        asserts: vec![(0, 1)],
        a: 0,
        b: 1,
    }
}

fn given_size() -> usize {
    size(&concrete())
}

fn destroyed(s: &Mini) -> usize {
    let missing0 = usize::from(!s.terms.contains(&0));
    let missing1 = usize::from(!s.terms.contains(&1));
    missing0 + missing1
}

fn classes(s: &Mini) -> usize {
    s.terms.len()
}

/// Swap 0 and 1 on the arb edge and on one concrete state.
/// The edge returns only on the second swap. The state keeps its size, and the
/// step image is the swapped step.
pub fn swap_rename_preserves_one_edge() -> bool {
    let arb = (0u8, 1u8);
    let once = (swap01(arb.0), swap01(arb.1));
    let twice = (swap01(once.0), swap01(once.1));
    let concrete = Mini {
        terms: vec![0, 1],
        asserts: vec![(0, 1)],
        a: 0,
        b: 1,
    };
    let renamed = rename01(&concrete);
    let stepped = step(&concrete);
    once != arb
        && twice == arb
        && size(&renamed) == size(&concrete)
        && same(&rename01(&stepped), &step(&renamed))
}

/// Fewest changes on this step are terms plus assertions minus the size of
/// what is given. That difference is 1. Destroyed original terms are 0 on
/// the concrete state and on its step.
pub fn fewest_changes_on_step() -> bool {
    let start = concrete();
    let stepped = step(&start);
    let given = given_size();
    size(&stepped) == stepped.terms.len() + stepped.asserts.len()
        && size(&stepped) == given + 1
        && size(&stepped) - given == 1
        && destroyed(&start) == 0
        && destroyed(&stepped) == 0
}

/// Class count is the term count. It does not drop on this step.
pub fn split_mono_on_step() -> bool {
    let start = concrete();
    classes(&start) <= classes(&step(&start))
}

/// The swap keeps the size difference from what is given, and the renamed
/// state still contains both original terms.
pub fn rename_keeps_formula() -> bool {
    let start = concrete();
    let given = given_size();
    let renamed = rename01(&start);
    size(&renamed) - given == size(&start) - given && destroyed(&renamed) == 0
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn second_discharge() {
        discharge_second();
        assert!(swap_rename_preserves_one_edge());
        assert!(fewest_changes_on_step());
        assert!(split_mono_on_step());
        assert!(rename_keeps_formula());
    }
}
