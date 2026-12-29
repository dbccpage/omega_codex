//! DER-16117 (`BINARY-WINDOW-COST`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/BinaryWindowCost.lean`:
//! `minimum_two_fields` (`ThreeReadings n ↔ 2 ≤ n`) and
//! `invariant_alternating_face_zero`.
//!
//! Task: a reading of the Boolean words of one fixed width onto three labels.
//! Comparison class: widths `0` through `16`. Cost measure: the width.
//! Widths `0` and `1` are listed in full. Widths `2` through `16` use the
//! `pairToFin3` padding from the Lean construction. The census does not
//! replace the statement for every natural width.
//!
//! Task: an integer face value that is unchanged by swapping the first two
//! arguments and sent to its negation by that same swap. Comparison class:
//! integers from `-256` through `256`. The only such value on that class is
//! `0`. A nonzero alternating value on the class is not reflection-invariant.
//! Pair-formation and the oriented face sign stay owed on `OWE-06`.

use super::pair_quotient::pair_to_fin3;

/// Largest width at which the padding construction is checked.
pub const CENSUS_WIDTH_MAX: usize = 16;

/// Inclusive bound for the integer face census.
pub const FACE_BOUND: i64 = 256;

/// Lean `read` in `minimum_two_fields`: the first two fields go through
/// `pairToFin3`, and every shorter word goes to `0`.
pub fn pair_window_reading(word: &[bool]) -> u8 {
    match word {
        [a, b, ..] => pair_to_fin3((*a, *b)),
        _ => 0,
    }
}

/// Boolean words of length `n`, in the order built by appending `false` then `true`.
pub fn words(n: usize) -> Vec<Vec<bool>> {
    let mut rows = vec![Vec::new()];
    for _ in 0..n {
        let mut next = Vec::with_capacity(rows.len() * 2);
        for row in rows {
            let mut with_false = row.clone();
            with_false.push(false);
            let mut with_true = row;
            with_true.push(true);
            next.push(with_false);
            next.push(with_true);
        }
        rows = next;
    }
    rows
}

/// Lean witness `a :: b :: replicate (n - 2) false` for a pair sent to `label`.
pub fn padded_witness(n: usize, label: u8) -> Option<Vec<bool>> {
    if n < 2 {
        return None;
    }
    let (a, b) = match label {
        0 => (false, false),
        1 => (false, true),
        2 => (true, false),
        _ => return None,
    };
    let mut word = vec![a, b];
    word.extend(std::iter::repeat(false).take(n - 2));
    Some(word)
}

/// The padding reading hits every label on words of length `n`.
pub fn padding_covers(n: usize) -> bool {
    (0..3u8).all(|label| {
        padded_witness(n, label).is_some_and(|word| word.len() == n && pair_window_reading(&word) == label)
    })
}

/// Every map from the words of length `n` into `{0, 1, 2}` misses a label.
/// Used only for `n < 2`, where there are one or two words.
pub fn reading_misses_a_label(n: usize) -> bool {
    let width = words(n).len();
    let total = 3usize.pow(u32::try_from(width).expect("word count fits in u32"));
    (0..total).all(|mut code| {
        let mut seen = [false; 3];
        for _ in 0..width {
            seen[code % 3] = true;
            code /= 3;
        }
        seen.iter().any(|hit| !*hit)
    })
}

/// `value == -value` if and only if `value == 0`, when the negation exists in `i64`.
pub fn invariant_alternating_only_at_zero(value: i64) -> bool {
    let Some(neg) = value.checked_neg() else {
        return false;
    };
    (value == neg) == (value == 0)
}

/// Both face equations: the swapped reading equals `value` and equals `-value`.
pub fn both_face_equations(value: i64, swapped: i64) -> bool {
    let Some(neg) = value.checked_neg() else {
        return false;
    };
    swapped == value && swapped == neg
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn widths_below_two_have_no_three_reading() {
        for n in 0..2 {
            assert!(reading_misses_a_label(n), "width {n}");
            assert!(!padding_covers(n), "width {n}");
        }
        assert_eq!(words(0).len(), 1);
        assert_eq!(words(1).len(), 2);
    }

    #[test]
    fn pair_quotient_padding_covers_widths_two_through_sixteen() {
        for n in 2..=CENSUS_WIDTH_MAX {
            assert!(padding_covers(n), "width {n}");
        }
    }

    #[test]
    fn reflection_invariant_alternating_value_is_zero_on_the_census() {
        for value in -FACE_BOUND..=FACE_BOUND {
            assert!(invariant_alternating_only_at_zero(value), "{value}");
        }
        assert!(both_face_equations(0, 0));
        assert!(!both_face_equations(1, -1));
        assert_ne!(1, 0);
    }
}
