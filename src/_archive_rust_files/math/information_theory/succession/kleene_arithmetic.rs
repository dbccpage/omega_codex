//! DER-16227 (`KLEENEARITHMETIC`).
//!
//! Finite census of `lean4/Computation/KleeneArithmetic.lean`. The Lean file is
//! unchanged. It imports `Computation.KleeneDeciders`. This census does not
//! redo that decider census, does not build Kleene codes, and does not decide
//! self-halting. `Recursive` at every input stays in Lean. DER-16223 stays in
//! Lean. No floating value is formed. Overflow is a failed check, not a
//! wrapped success.
//!
//! `pair` is the same square shell: `b*b+a` when `a<b`, and `a*a+a+b`
//! otherwise. `next` walks that shell so `pair` of the image is `pair` plus 1.
//! `unpair(0)` is `(0,0)` and `unpair(n+1)` is `next` of `unpair(n)`. On `n`
//! from 0 through 80, and on each half-step result, this census iterates that
//! definition. The addition, multiplication, branch, and `halfStep` ticks call
//! the square-shell inverse. That inverse agrees with the iteration on those
//! 81 values. It is not a second pairing and not a second census.
//!
//! `recur f g a 0` is `f a`. `recur f g a (n+1)` is `g` of `pair a (pair n v)`
//! where `v` is the previous value. The addition tick adds 1 to the inner
//! second coordinate. The multiplication tick adds the outer first coordinate
//! to that inner value. The branch tick reads the second coordinate of the
//! first component, so zero steps return the left value and a positive step
//! count returns the right value. `halfStep` reads the previous pair and emits
//! `pair` of the sum of its components with the bit that is 1 exactly when the
//! second component was 0.
//!
//! Task: for `a` and `b` from 0 through 8, check `unpair(pair a b) = (a, b)`
//! and `pair(next a b) = pair a b + 1`. For `n` from 0 through 80, check
//! `pair(unpair n) = n`; the left and right of that unpair recombine to `n`,
//! which is the same row. For `a` and `k` from 0 through 12, check the
//! addition recursion equals `a+k`. For `a` and `k` from 0 through 8, check
//! the multiplication recursion equals `a*k`. For `a` and `b` from 0 through 4
//! and `test` in `{0, 1, 2}`, check the branch recursion equals `a` when
//! `test` is 0 and `b` otherwise. For `n` from 0 through 32, check that
//! iterating `halfStep` from 0 for `n` steps unpairs to `(n/2, n%2)`. A
//! constant built by `k` successors of zero equals `k` for `k` from 0 through
//! 8, on the one input 0. An argument above these bounds is not a row.
//!
//! Comparison class: those pair coordinates, those 81 codes, the addition and
//! multiplication boxes, the branch triples, the half-step iterations, and the
//! nine constants on one input. A Kleene code is not a row. `Recursive` at
//! every input is not a row. Self-halting is not a row. DER-16223 is not a row.
//! The DER-16226 decider rows are not recounted here.
//!
//! Cost: 610 checked rows. The bound on each box is the largest argument of
//! that box. It is not a bound on every intermediate pair code: the ticks read
//! codes past 80, and a half-step result for `n = 32` is `pair(16, 0) = 272`.

/// Largest coordinate of the `unpair(pair)` and `next` box.
pub const PAIR_COORD_MAX: u32 = 8;

/// Largest code of the iterative `unpair` box. `9*9 - 1`.
pub const UNPAIR_MAX: u32 = 80;

/// Largest argument of the addition box.
pub const ADD_MAX: u32 = 12;

/// Largest argument of the multiplication box.
pub const MUL_MAX: u32 = 8;

/// Largest value argument of the branch box.
pub const BRANCH_MAX: u32 = 4;

/// Largest half-step iteration count.
pub const HALF_MAX: u32 = 32;

/// Largest successor count of the constant box.
pub const CONST_MAX: u32 = 8;

/// The one input at which each constant is checked.
pub const CONST_INPUT: u32 = 0;

/// Coordinates in `0..=8`: `9*9`.
pub const PAIR_ROWS: u32 = 81;

/// `next` on those same coordinates.
pub const NEXT_ROWS: u32 = 81;

/// Codes `0..=80`.
pub const UNPAIR_ROWS: u32 = 81;

/// Addition arguments in `0..=12`: `13*13`.
pub const ADD_ROWS: u32 = 169;

/// Multiplication arguments in `0..=8`: `9*9`.
pub const MUL_ROWS: u32 = 81;

/// Branch values in `0..=4` and tests `{0, 1, 2}`: `5*5*3`.
pub const BRANCH_ROWS: u32 = 75;

/// Iterations `0..=32`.
pub const HALF_ROWS: u32 = 33;

/// Constants `k` from 0 through 8, one input each.
pub const CONST_ROWS: u32 = 9;

/// This census builds no Kleene code.
pub const CODE_ROWS: u32 = 0;

/// Self-halting is not a row of this census.
pub const SELF_HALTING_ROWS: u32 = 0;

/// `Recursive` at every input is not a row of this census.
pub const EVERY_INPUT_ROWS: u32 = 0;

/// DER-16223 is not a row of this census.
pub const SEQUENCING_ROWS: u32 = 0;

/// Checked rows. Recombination of left and right is the `unpair` row, not a
/// second carrier. Codes, self-halting, every input, and sequencing add nothing.
pub const COST: u32 = 610;

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub pair_rows: u32,
    pub next_rows: u32,
    pub unpair_rows: u32,
    pub recombine_rows: u32,
    pub shell_agree_rows: u32,
    pub add_rows: u32,
    pub mul_rows: u32,
    pub branch_rows: u32,
    pub half_rows: u32,
    pub const_rows: u32,
    pub const_input: u32,
    pub code_rows: u32,
    pub self_halting_rows: u32,
    pub every_input_rows: u32,
    pub sequencing_rows: u32,
    pub cost: u32,
}

/// Square-shell pairing. `a < b` selects the `b*b+a` shell.
pub fn pair(a: u32, b: u32) -> Option<u32> {
    if a < b {
        b.checked_mul(b)?.checked_add(a)
    } else {
        a.checked_mul(a)?.checked_add(a)?.checked_add(b)
    }
}

/// One step along the shell. `pair` of the image is `pair` plus 1.
pub fn next(a: u32, b: u32) -> Option<(u32, u32)> {
    if a < b {
        let a1 = a.checked_add(1)?;
        if a1 < b {
            Some((a1, b))
        } else {
            Some((b, 0))
        }
    } else if b < a {
        Some((a, b.checked_add(1)?))
    } else {
        Some((0, a.checked_add(1)?))
    }
}

/// `unpair` by iterating [`next`] from `(0, 0)`.
pub fn unpair_iter(n: u32) -> Option<(u32, u32)> {
    let mut point = (0u32, 0u32);
    for _step in 0..n {
        point = next(point.0, point.1)?;
    }
    Some(point)
}

/// Square-shell inverse of [`pair`]. Agrees with [`unpair_iter`] on `0..=80`.
fn unpair_shell(n: u32) -> Option<(u32, u32)> {
    let mut max = 0u32;
    loop {
        let square = max.checked_mul(max)?;
        let next_max = max.checked_add(1)?;
        let next_square = next_max.checked_mul(next_max)?;
        if square <= n && n < next_square {
            let offset = n.checked_sub(square)?;
            if offset < max {
                return Some((offset, max));
            }
            return Some((max, offset.checked_sub(max)?));
        }
        if square > n {
            return None;
        }
        max = next_max;
    }
}

fn recur(
    f: impl Fn(u32) -> Option<u32>,
    g: impl Fn(u32) -> Option<u32>,
    param: u32,
    steps: u32,
) -> Option<u32> {
    let mut value = f(param)?;
    for step in 0..steps {
        let packed_step = pair(step, value)?;
        let z = pair(param, packed_step)?;
        value = g(z)?;
    }
    Some(value)
}

/// Inner second coordinate plus 1.
fn add_tick(z: u32) -> Option<u32> {
    let (_left, inner) = unpair_shell(z)?;
    let (_step, value) = unpair_shell(inner)?;
    value.checked_add(1)
}

/// Inner second coordinate plus the outer first coordinate.
fn mul_tick(z: u32) -> Option<u32> {
    let (left, inner) = unpair_shell(z)?;
    let (_step, value) = unpair_shell(inner)?;
    value.checked_add(left)
}

/// Second coordinate of the first component.
fn branch_tick(z: u32) -> Option<u32> {
    let (first, _second) = unpair_shell(z)?;
    let (_left, right) = unpair_shell(first)?;
    Some(right)
}

/// Previous pair, then `pair` of the component sum with the zero-bit.
fn half_step(z: u32) -> Option<u32> {
    let (_left, inner) = unpair_shell(z)?;
    let (_step, last) = unpair_shell(inner)?;
    let (a, b) = unpair_shell(last)?;
    let sum = a.checked_add(b)?;
    let bit = if b == 0 { 1 } else { 0 };
    pair(sum, bit)
}

fn add_recur(a: u32, k: u32) -> Option<u32> {
    recur(|param| Some(param), add_tick, a, k)
}

fn mul_recur(a: u32, k: u32) -> Option<u32> {
    recur(|_| Some(0), mul_tick, a, k)
}

fn branch_recur(left_value: u32, right_value: u32, test: u32) -> Option<u32> {
    let packed = pair(left_value, right_value)?;
    recur(
        |param| {
            let (left, _right) = unpair_shell(param)?;
            Some(left)
        },
        branch_tick,
        packed,
        test,
    )
}

fn half_iter(steps: u32) -> Option<u32> {
    let start = pair(0, 0)?;
    recur(|_| Some(start), half_step, 0, steps)
}

/// `k` successors of zero. The input is not read.
fn const_succ(k: u32, input: u32) -> Option<u32> {
    let _input = input;
    let mut value = 0u32;
    for _step in 0..k {
        value = value.checked_add(1)?;
    }
    Some(value)
}

fn pair_coord_row(a: u32, b: u32) -> bool {
    a <= PAIR_COORD_MAX && b <= PAIR_COORD_MAX
}

fn unpair_row(n: u32) -> bool {
    n <= UNPAIR_MAX
}

fn add_row(a: u32, k: u32) -> bool {
    a <= ADD_MAX && k <= ADD_MAX
}

fn mul_row(a: u32, k: u32) -> bool {
    a <= MUL_MAX && k <= MUL_MAX
}

fn branch_row(a: u32, b: u32, test: u32) -> bool {
    a <= BRANCH_MAX && b <= BRANCH_MAX && (test == 0 || test == 1 || test == 2)
}

fn half_row(n: u32) -> bool {
    n <= HALF_MAX
}

fn const_row(k: u32, input: u32) -> bool {
    k <= CONST_MAX && input == CONST_INPUT
}

fn row_cost(census: &Census) -> Option<u32> {
    census
        .pair_rows
        .checked_add(census.next_rows)?
        .checked_add(census.unpair_rows)?
        .checked_add(census.add_rows)?
        .checked_add(census.mul_rows)?
        .checked_add(census.branch_rows)?
        .checked_add(census.half_rows)?
        .checked_add(census.const_rows)
}

/// One pass over the comparison class. `None` is a failed check.
pub fn kleene_arithmetic_census() -> Option<Census> {
    let mut pair_rows = 0u32;
    let mut next_rows = 0u32;
    for a in 0..=PAIR_COORD_MAX {
        for b in 0..=PAIR_COORD_MAX {
            let packed = pair(a, b)?;
            let decoded = unpair_iter(packed)?;
            if decoded != (a, b) {
                return None;
            }
            pair_rows = pair_rows.checked_add(1)?;

            let (na, nb) = next(a, b)?;
            let stepped = pair(na, nb)?;
            let expected = packed.checked_add(1)?;
            if stepped != expected {
                return None;
            }
            next_rows = next_rows.checked_add(1)?;
        }
    }

    let mut unpair_rows = 0u32;
    let mut recombine_rows = 0u32;
    let mut shell_agree_rows = 0u32;
    for n in 0..=UNPAIR_MAX {
        let (left, right) = unpair_iter(n)?;
        let shell = unpair_shell(n)?;
        if shell != (left, right) {
            return None;
        }
        shell_agree_rows = shell_agree_rows.checked_add(1)?;
        let recombined = pair(left, right)?;
        if recombined != n {
            return None;
        }
        unpair_rows = unpair_rows.checked_add(1)?;
        recombine_rows = recombine_rows.checked_add(1)?;
    }

    let mut add_rows = 0u32;
    for a in 0..=ADD_MAX {
        for k in 0..=ADD_MAX {
            let got = add_recur(a, k)?;
            let expected = a.checked_add(k)?;
            if got != expected {
                return None;
            }
            add_rows = add_rows.checked_add(1)?;
        }
    }

    let mut mul_rows = 0u32;
    for a in 0..=MUL_MAX {
        for k in 0..=MUL_MAX {
            let got = mul_recur(a, k)?;
            let expected = a.checked_mul(k)?;
            if got != expected {
                return None;
            }
            mul_rows = mul_rows.checked_add(1)?;
        }
    }

    let mut branch_rows = 0u32;
    for a in 0..=BRANCH_MAX {
        for b in 0..=BRANCH_MAX {
            for test in [0u32, 1, 2] {
                let got = branch_recur(a, b, test)?;
                let expected = if test == 0 { a } else { b };
                if got != expected {
                    return None;
                }
                branch_rows = branch_rows.checked_add(1)?;
            }
        }
    }

    let mut half_rows = 0u32;
    for n in 0..=HALF_MAX {
        let value = half_iter(n)?;
        let quotient = n / 2;
        let remainder = n % 2;
        let expected = pair(quotient, remainder)?;
        if value != expected {
            return None;
        }
        let decoded = unpair_iter(expected)?;
        if decoded != (quotient, remainder) {
            return None;
        }
        half_rows = half_rows.checked_add(1)?;
    }

    let mut const_rows = 0u32;
    for k in 0..=CONST_MAX {
        let got = const_succ(k, CONST_INPUT)?;
        if got != k {
            return None;
        }
        const_rows = const_rows.checked_add(1)?;
    }

    let census = Census {
        pair_rows,
        next_rows,
        unpair_rows,
        recombine_rows,
        shell_agree_rows,
        add_rows,
        mul_rows,
        branch_rows,
        half_rows,
        const_rows,
        const_input: CONST_INPUT,
        code_rows: CODE_ROWS,
        self_halting_rows: SELF_HALTING_ROWS,
        every_input_rows: EVERY_INPUT_ROWS,
        sequencing_rows: SEQUENCING_ROWS,
        cost: 0,
    };
    let cost = row_cost(&census)?;
    if cost != COST
        || census.recombine_rows != census.unpair_rows
        || census.shell_agree_rows != census.unpair_rows
    {
        return None;
    }
    Some(Census { cost, ..census })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kleene_arithmetic_census_counts() {
        assert_eq!(pair(0, 0), Some(0));
        assert_eq!(next(0, 0), Some((0, 1)));
        assert_eq!(unpair_iter(0), Some((0, 0)));
        assert_eq!(unpair_iter(4), Some((0, 2)));
        assert_eq!(add_recur(2, 3), Some(5));
        assert_eq!(mul_recur(3, 2), Some(6));
        assert_eq!(branch_recur(4, 1, 0), Some(4));
        assert_eq!(branch_recur(4, 1, 2), Some(1));
        assert_eq!(const_succ(5, CONST_INPUT), Some(5));

        let census = kleene_arithmetic_census().expect("census arithmetic fits");
        assert_eq!(census.pair_rows, PAIR_ROWS);
        assert_eq!(census.next_rows, NEXT_ROWS);
        assert_eq!(census.unpair_rows, UNPAIR_ROWS);
        assert_eq!(census.recombine_rows, UNPAIR_ROWS);
        assert_eq!(census.shell_agree_rows, UNPAIR_ROWS);
        assert_eq!(census.add_rows, ADD_ROWS);
        assert_eq!(census.mul_rows, MUL_ROWS);
        assert_eq!(census.branch_rows, BRANCH_ROWS);
        assert_eq!(census.half_rows, HALF_ROWS);
        assert_eq!(census.const_rows, CONST_ROWS);
        assert_eq!(census.const_input, CONST_INPUT);
        assert_eq!(census.code_rows, CODE_ROWS);
        assert_eq!(census.self_halting_rows, SELF_HALTING_ROWS);
        assert_eq!(census.every_input_rows, EVERY_INPUT_ROWS);
        assert_eq!(census.sequencing_rows, SEQUENCING_ROWS);
        assert_eq!(census.cost, COST);
    }

    /// An argument above a box is not a row. Codes, self-halting, every input,
    /// and DER-16223 are not rows.
    #[test]
    fn kleene_arithmetic_outside_rows_are_not_counted() {
        assert!(pair_coord_row(PAIR_COORD_MAX, PAIR_COORD_MAX));
        assert!(!pair_coord_row(PAIR_COORD_MAX.checked_add(1).expect("9 fits"), 0));
        assert!(!pair_coord_row(0, 9));

        assert!(unpair_row(UNPAIR_MAX));
        assert!(!unpair_row(UNPAIR_MAX.checked_add(1).expect("81 fits")));

        assert!(add_row(ADD_MAX, ADD_MAX));
        assert!(!add_row(ADD_MAX.checked_add(1).expect("13 fits"), 0));
        assert!(!add_row(0, 13));

        assert!(mul_row(MUL_MAX, MUL_MAX));
        assert!(!mul_row(MUL_MAX.checked_add(1).expect("9 fits"), 0));
        assert!(!mul_row(0, 9));

        assert!(branch_row(BRANCH_MAX, BRANCH_MAX, 2));
        assert!(!branch_row(BRANCH_MAX.checked_add(1).expect("5 fits"), 0, 0));
        assert!(!branch_row(0, 5, 0));
        assert!(!branch_row(0, 0, 3));

        assert!(half_row(HALF_MAX));
        assert!(!half_row(HALF_MAX.checked_add(1).expect("33 fits")));

        assert!(const_row(CONST_MAX, CONST_INPUT));
        assert!(!const_row(CONST_MAX.checked_add(1).expect("9 fits"), CONST_INPUT));
        assert!(!const_row(0, CONST_INPUT.checked_add(1).expect("1 fits")));

        let census = kleene_arithmetic_census().expect("census arithmetic fits");
        assert_eq!(census.code_rows, 0);
        assert_eq!(census.self_halting_rows, 0);
        assert_eq!(census.every_input_rows, 0);
        assert_eq!(census.sequencing_rows, 0);
        assert_eq!(census.cost, COST);
        assert_ne!(census.cost, 0);
    }
}
