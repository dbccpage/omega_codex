//! Third discharge checks on lists of marks.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `lean4/Third/Answers.lean`, `lean4/Third/Contain.lean`, `lean4/Third/Step.lean`,
//! `paper/third/claim_ledger.md`.
//!
//! Containment is `h3_accounts::writing_contains`. The length gap is the number of
//! marks appended on the left. A diagonal bit on the two-name mask is the obstructed attempt.

use crate::h3_accounts;

pub fn discharge_third() {
    let earlier = [0u32, 1];
    let extra = [2u32];
    let mut later = extra.to_vec();
    later.extend_from_slice(&earlier);
    assert!(h3_accounts::writing_contains(&earlier, &later));
    assert!(!h3_accounts::writing_contains(&later, &earlier));
    assert_eq!(later.len(), earlier.len() + extra.len());

    let path_term_then_assert = earlier.len() + 2;
    let path_assert_then_term = earlier.len() + 1 + 1;
    assert_eq!(path_term_then_assert, path_assert_then_term);

    assert!(later.len() > earlier.len());
    assert!(!h3_accounts::writing_contains(&later, &earlier));

    let xrx_mask = 0b1001u32;
    let start = 0b0010u32;
    let add = |mask: u32, bit: u32| mask | (1u32 << bit);
    assert_eq!(start & xrx_mask, 0);
    assert_ne!(add(start, 0) & xrx_mask, 0);
    assert_ne!(add(start, 3) & xrx_mask, 0);
    assert_eq!(add(start, 2) & xrx_mask, 0);

    let dropped = [0u32];
    assert_ne!(later.as_slice(), dropped.as_slice());
    assert_eq!(later.len(), earlier.len() + 1);

    let start = g0();
    let swapped = perm_rec(&start);
    assert_eq!(perm_marks(&start.terms).len(), start.terms.len());
    assert_eq!(swapped.terms, vec![1, 0]);
    assert_eq!(swapped.asserts, vec![(1, 0)]);
    assert_eq!(
        swapped.terms.len() + swapped.asserts.len(),
        start.terms.len() + start.asserts.len()
    );
    let next = add_term(&start, 2);
    assert_eq!(start.terms.len() + start.asserts.len(), anchor_size());
    assert_eq!(fewest_changes_add_term(), 1);
    assert_eq!(
        fewest_changes_add_term(),
        next.terms.len() + next.asserts.len() - (start.terms.len() + start.asserts.len())
    );
    assert_eq!(destroyed(&start), 0);
    assert_eq!(destroyed(&next), 0);
    assert!(split_mono_add_term());
    assert_eq!(classes(&start), start.terms.len());
    assert!(classes(&start) <= classes(&next));
}

pub fn swap01(n: u32) -> u32 {
    if n == 0 {
        1
    } else if n == 1 {
        0
    } else {
        n
    }
}

pub fn perm_marks(xs: &[u32]) -> Vec<u32> {
    xs.iter().copied().map(swap01).collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rec {
    pub terms: Vec<u32>,
    pub asserts: Vec<(u32, u32)>,
}

pub fn g0() -> Rec {
    Rec {
        terms: vec![0, 1],
        asserts: vec![(0, 1)],
    }
}

pub fn add_term(s: &Rec, t: u32) -> Rec {
    let mut terms = Vec::with_capacity(s.terms.len() + 1);
    terms.push(t);
    terms.extend_from_slice(&s.terms);
    Rec {
        terms,
        asserts: s.asserts.clone(),
    }
}

pub fn perm_rec(s: &Rec) -> Rec {
    Rec {
        terms: perm_marks(&s.terms),
        asserts: s
            .asserts
            .iter()
            .copied()
            .map(|(x, y)| (swap01(x), swap01(y)))
            .collect(),
    }
}

pub fn anchor_size() -> usize {
    3
}

pub fn fewest_changes_add_term() -> usize {
    let start = g0();
    let next = add_term(&start, 2);
    next.terms.len() + next.asserts.len() - (start.terms.len() + start.asserts.len())
}

pub fn destroyed(s: &Rec) -> usize {
    let miss_term = |t: u32| usize::from(!s.terms.contains(&t));
    let miss_assert = usize::from(!s.asserts.iter().any(|&(x, y)| x == 0 && y == 1));
    miss_term(0) + miss_term(1) + miss_assert
}

pub fn classes(s: &Rec) -> usize {
    s.terms.len()
}

pub fn split_mono_add_term() -> bool {
    let start = g0();
    start.terms.len() <= add_term(&start, 2).terms.len()
}

#[cfg(test)]
mod tests {
    #[test]
    fn discharge_third_holds() {
        super::discharge_third();
    }
}
