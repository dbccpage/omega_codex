//! Thirteenth discharge: two multiplicity states, one coarser sum, one canonical writing.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Source read: `lean4/Thirteenth/Rename.lean` (`coarse_swap`).
//!
//! Task: name one canonical writing of `0 r 1` and `0 s 1` after the coarser sum.
//! Comparison class: two-term multiplicity states, quotiented by the sum of the two
//! relations and by the swap of the two terms.
//! Cost measure: the coarser sum at each ordered pair.
//!
//! Cells are `(0,0), (0,1), (1,0), (1,1)`. Swapping the two terms sends index `i`
//! to `3 - i`. The canonical writing is the lesser of the summed table and that swap.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct MulState {
    r: [u32; 4],
    s: [u32; 4],
}

fn coarse(state: &MulState) -> [u32; 4] {
    [
        state.r[0] + state.s[0],
        state.r[1] + state.s[1],
        state.r[2] + state.s[2],
        state.r[3] + state.s[3],
    ]
}

fn exchange(state: &MulState) -> MulState {
    MulState {
        r: state.s,
        s: state.r,
    }
}

fn swap_terms(table: [u32; 4]) -> [u32; 4] {
    [table[3], table[2], table[1], table[0]]
}

fn canonical_ninth(state: &MulState) -> [u32; 4] {
    let sum = coarse(state);
    let swapped = swap_terms(sum);
    if sum <= swapped { sum } else { swapped }
}

pub fn discharge_thirteenth() {
    let r_side = MulState {
        r: [0, 1, 0, 0],
        s: [0, 0, 0, 0],
    };
    let s_side = MulState {
        r: [0, 0, 0, 0],
        s: [0, 1, 0, 0],
    };
    assert_ne!(r_side, s_side);
    assert_eq!(coarse(&r_side), coarse(&s_side));
    assert_eq!(coarse(&r_side), [0, 1, 0, 0]);
    assert_eq!(canonical_ninth(&r_side), canonical_ninth(&s_side));
    assert_eq!(canonical_ninth(&r_side), [0, 0, 1, 0]);
    assert_eq!(exchange(&r_side), s_side);
    assert_eq!(coarse(&exchange(&r_side)), coarse(&r_side));
}

#[cfg(test)]
mod tests {
    use super::discharge_thirteenth;

    #[test]
    fn coarse_sum_quotient() {
        discharge_thirteenth();
    }
}
