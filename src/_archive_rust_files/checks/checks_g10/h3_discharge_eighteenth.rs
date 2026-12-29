//! Eighteenth discharge at one term bound.
//! Calls `letter_supply`, `orbit_and_aut`, `cost_anchored`, `explore_written`, and `bfs`.
//! Counts are computed. `letter_supply` is the falling product divided by `aut`.

use crate::h3_close_seventeen_family::{
    bfs, cost_anchored, explore_written, fact, from_pairs, given, letter_supply, orbit_and_aut,
    Ix, Listing,
};

fn orbit_product_at_bound(n: u8) -> bool {
    let masks = 1u32 << (n as u32 * n as u32);
    for mask in 0..masks {
        let bare = Ix { n, mask, names: None };
        let (orbit, aut) = orbit_and_aut(bare);
        if orbit as u64 * aut as u64 != fact(n) {
            return false;
        }
        for a in 0..n {
            for b in 0..n {
                let named = Ix {
                    n,
                    mask,
                    names: Some((a, b)),
                };
                let (orbit, aut) = orbit_and_aut(named);
                if orbit as u64 * aut as u64 != fact(n) {
                    return false;
                }
            }
        }
    }
    true
}

pub fn discharge_eighteenth() -> u128 {
    let supply = letter_supply(3, 1, 25);
    let start = given(false, true);
    assert_eq!(start.n, 2);
    assert!(orbit_product_at_bound(start.n));
    let (orbit, aut) = orbit_and_aut(start);
    assert_eq!(orbit as u64 * aut as u64, fact(start.n));
    assert_eq!((orbit, aut), (2, 1));
    let cleared = from_pairs(2, std::iter::empty::<(u8, u8)>(), Some((0, 1)));
    let written = explore_written(start, 3, 1);
    let walked = bfs(start, 3, 1, Listing::Base);
    let round = *written.get(&cleared).expect("remove sits in the one-round written walk");
    assert_eq!(walked.get(&cleared).copied(), Some(round));
    assert_eq!(round as i32, cost_anchored(cleared, false));
    supply
}
