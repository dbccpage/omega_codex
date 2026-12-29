//! DER-16228 (`CANONICALSTARTWORD`).
//!
//! Finite census of `lean4/Computation/CanonicalStartWord.lean`. The Lean file
//! is unchanged. It imports `Computation.KleeneArithmetic` and
//! `Computation.TuringRewriting`. This census does not recount the DER-16227
//! pairing rows, does not build a Kleene code, does not quantify over every
//! numbering or every machine, does not simulate the interpreter, and does not
//! decide self-halting. `start_name_computable`, `closure_under_start`, and
//! `interpreter_bundle` stay in Lean. DER-16223 stays in Lean. No floating
//! value is formed. Overflow is a failed check, not a wrapped success.
//!
//! `bits(0)` is empty. For a positive `n`, `bits(n)` is the least bit, odd as
//! true, followed by `bits(n/2)`. Reading that list as binary, least bit
//! first, is the same row. `canonical` puts the entry state on the bottom
//! mark, an empty left list, and the reversed bits on the right, `bitOne` for
//! true and `bitZero` for false. `cfgWord` is lend, the reversed left symbols,
//! the state, the head symbol, the right symbols, and rend. With the left list
//! empty the word is lend, state, bottom, the reversed bit marks, and rend.
//!
//! The six marks use base 8: lend tag 0, rend tag 1, state tag 2, bottom tag
//! 3, bitZero tag 4, and bitOne tag 5. `nameWord` folds `base*v+tag` from the
//! accumulator 1. `render` is that fold on the reversed bit digits. `render`
//! of 0 is the head, the fold of the three-mark prefix. For a positive `n`,
//! `render(n)` is `base*render(n/2)` plus the digit tag of the low bit. The
//! name of the configuration word is `base` times that render plus the rend
//! tag.
//!
//! `pair` is the square shell, used only to pack the update triple. `update`
//! consumes one low digit from the remaining input. `steps` starts at
//! `pair n (pair 1 0)` and applies `update` `n` times. After those updates the
//! remaining component is 0 and `finish` equals `render`.
//!
//! Task: for `n` from 0 through 32, check `bits` and that reading them as
//! binary recovers `n`; check the configuration word and that its name equals
//! `base*render(head)+rend`; check the render recurrence; check that `n`
//! updates leave remaining 0 and `finish` equal to that render. Separately,
//! for base 2 and tags 0 and 1, check that all 127 words of length 0 through 6
//! have distinct names. An argument above 32 is not a canonical row. Base 1 is
//! not a row. A word of length 7 is not a row. Two different symbols that both
//! have tag 0 are not an injective-tag row.
//!
//! Comparison class: the 33 arguments `n` from 0 through 32, once each for
//! bits, the canonical word, the render recurrence, and the finish state, and
//! the 127 binary words of length at most 6. Reading the bits is the bit row,
//! not a second carrier. Every numbering, every machine, interpreter
//! simulation, self-halting, and DER-16223 are not rows.
//!
//! Cost: 259 checked rows. The bound 32 is the largest canonical argument. It
//! is not a bound on every intermediate pair code.

use num_traits::ToPrimitive;

/// Largest canonical argument. `n` from 0 through 32.
pub const CANONICAL_MAX: u128 = 32;

/// Arguments `0..=32`.
pub const CANONICAL_ARGS: u32 = 33;

/// Bit rows. Binary recovery is this row, not a second carrier.
pub const BIT_ROWS: u32 = 33;

/// Configuration-word rows, including the name formula.
pub const CANONICAL_ROWS: u32 = 33;

/// Render-recurrence rows. `n = 0` is the head.
pub const RENDER_ROWS: u32 = 33;

/// Finish rows. Remaining 0 and `finish = render` are this row.
pub const FINISH_ROWS: u32 = 33;

/// Positional base of the six marks.
pub const MARK_BASE: u128 = 8;

/// Left end marker.
pub const TAG_LEND: u128 = 0;

/// Right end marker.
pub const TAG_REND: u128 = 1;

/// Entry state.
pub const TAG_STATE: u128 = 2;

/// Bottom mark under the entry state.
pub const TAG_BOTTOM: u128 = 3;

/// Binary digit 0.
pub const TAG_BIT_ZERO: u128 = 4;

/// Binary digit 1. Odd is true.
pub const TAG_BIT_ONE: u128 = 5;

/// Fold of lend, state, and bottom from the accumulator 1.
pub const HEAD: u128 = 531;

/// Base of the injective-name box. Base 1 is not a row.
pub const NAME_BASE: u128 = 2;

/// Largest word length of the injective-name box. Length 7 is not a row.
pub const NAME_LEN_MAX: u32 = 6;

/// Words over `{0, 1}` of length 0 through 6: `1+2+4+8+16+32+64`.
pub const NAME_ROWS: u32 = 127;

/// Every numbering stays in Lean.
pub const NUMBERING_ROWS: u32 = 0;

/// Every machine stays in Lean. The interpreter is not simulated.
pub const MACHINE_ROWS: u32 = 0;

/// Self-halting is not a row of this census.
pub const SELF_HALTING_ROWS: u32 = 0;

/// DER-16223 is not a row of this census.
pub const SEQUENCING_ROWS: u32 = 0;

/// Checked rows.
pub const COST: u32 = 259;

/// Counts for one pass over the comparison class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub bit_rows: u32,
    pub recover_rows: u32,
    pub canonical_rows: u32,
    pub render_rows: u32,
    pub finish_rows: u32,
    pub name_rows: u32,
    pub numbering_rows: u32,
    pub machine_rows: u32,
    pub self_halting_rows: u32,
    pub sequencing_rows: u32,
    pub cost: u32,
}

/// Entry configuration: state on the bottom mark, empty left list, reversed bits on the right.
struct Cfg {
    state: u128,
    head: u128,
    left: Vec<u128>,
    right: Vec<u128>,
}

fn canonical_row(n: u128) -> bool {
    n <= CANONICAL_MAX
}

fn name_word_row(len: u32, base: u128) -> bool {
    base == NAME_BASE && len <= NAME_LEN_MAX
}

/// Tags 0 and 1 at base 2. A repeated tag is not an injective-tag row.
fn injective_tag_row(tags: &[u128], base: u128) -> bool {
    base == NAME_BASE && tags.len() == 2 && tags[0] < base && tags[1] < base && tags[0] != tags[1]
}

/// Square-shell pairing. `a < b` selects the `b*b+a` shell.
fn pair(a: u128, b: u128) -> Option<u128> {
    if a < b {
        b.checked_mul(b)?.checked_add(a)
    } else {
        a.checked_mul(a)?.checked_add(a)?.checked_add(b)
    }
}

/// Square-shell inverse of [`pair`]. Not a second pairing census.
fn unpair(n: u128) -> Option<(u128, u128)> {
    let max = engine_number_theory::rational::checked_integer_sqrt(&num_bigint::BigInt::from(n))?
        .to_u128()?;
    let square = max.checked_mul(max)?;
    let next = max.checked_add(1)?;
    let next_square = next.checked_mul(next)?;
    if square > n || n >= next_square {
        return None;
    }
    let offset = n.checked_sub(square)?;
    if offset < max {
        Some((offset, max))
    } else {
        Some((max, offset.checked_sub(max)?))
    }
}

/// Least bit first. Empty at 0; otherwise odd-as-true, then the bits of `n/2`.
fn bits(n: u128) -> Vec<bool> {
    let mut out = Vec::new();
    let mut rest = n;
    while rest != 0 {
        out.push(rest % 2 != 0);
        rest /= 2;
    }
    out
}

fn bits_match(n: u128) -> bool {
    let got = bits(n);
    if n == 0 {
        return got.is_empty();
    }
    let low = n % 2 != 0;
    if got.first() != Some(&low) {
        return false;
    }
    let tail = bits(n / 2);
    got[1..] == tail[..]
}

/// Least bit first: place `2^i` on the `i`-th entry.
fn read_binary(bits: &[bool]) -> Option<u128> {
    let mut value = 0u128;
    let mut place = 1u128;
    for bit in bits {
        if *bit {
            value = value.checked_add(place)?;
        }
        place = place.checked_mul(2)?;
    }
    Some(value)
}

fn digit_tag(bit: bool) -> u128 {
    if bit {
        TAG_BIT_ONE
    } else {
        TAG_BIT_ZERO
    }
}

fn canonical(n: u128) -> Cfg {
    let mut reversed = bits(n);
    reversed.reverse();
    let right = reversed.into_iter().map(digit_tag).collect();
    Cfg {
        state: TAG_STATE,
        head: TAG_BOTTOM,
        left: Vec::new(),
        right,
    }
}

/// lend, reversed left symbols, state, head, right symbols, rend.
fn cfg_word(cfg: &Cfg) -> Vec<u128> {
    let mut word = Vec::with_capacity(4 + cfg.left.len() + cfg.right.len());
    word.push(TAG_LEND);
    for mark in cfg.left.iter().rev() {
        word.push(*mark);
    }
    word.push(cfg.state);
    word.push(cfg.head);
    word.extend(cfg.right.iter().copied());
    word.push(TAG_REND);
    word
}

fn reversed_bit_marks(n: u128) -> Vec<u128> {
    let mut reversed = bits(n);
    reversed.reverse();
    reversed.into_iter().map(digit_tag).collect()
}

/// Fold `base*v+tag` from `acc`.
fn write(base: u128, mut acc: u128, digits: &[u128]) -> Option<u128> {
    for digit in digits {
        acc = base.checked_mul(acc)?.checked_add(*digit)?;
    }
    Some(acc)
}

fn name_word(base: u128, tags: &[u128]) -> Option<u128> {
    write(base, 1, tags)
}

fn three_mark_head() -> Option<u128> {
    write(MARK_BASE, 1, &[TAG_LEND, TAG_STATE, TAG_BOTTOM])
}

/// Fold of the reversed bit digits from `initial`.
fn render(base: u128, bit_zero: u128, bit_one: u128, initial: u128, n: u128) -> Option<u128> {
    let mut reversed = bits(n);
    reversed.reverse();
    let digits: Vec<u128> = reversed
        .into_iter()
        .map(|bit| if bit { bit_one } else { bit_zero })
        .collect();
    write(base, initial, &digits)
}

/// Remaining input, place column, and accumulated suffix. The packing is `pair`.
fn opened(z: u128) -> Option<(u128, u128, u128)> {
    let (remaining, rest) = unpair(z)?;
    let (column, suffix) = unpair(rest)?;
    let inner = pair(column, suffix)?;
    let back = pair(remaining, inner)?;
    if back != z {
        return None;
    }
    Some((remaining, column, suffix))
}

/// One low digit. A zero remainder is left in place.
fn update(base: u128, bit_zero: u128, bit_one: u128, z: u128) -> Option<u128> {
    let (remaining, column, suffix) = opened(z)?;
    if remaining == 0 {
        return Some(z);
    }
    let digit = if remaining % 2 == 0 { bit_zero } else { bit_one };
    let new_remaining = remaining / 2;
    let new_column = base.checked_mul(column)?;
    let new_suffix = suffix.checked_add(column.checked_mul(digit)?)?;
    let inner = pair(new_column, new_suffix)?;
    pair(new_remaining, inner)
}

/// `pair n (pair 1 0)`, then `n` updates.
fn steps(base: u128, bit_zero: u128, bit_one: u128, n: u128) -> Option<u128> {
    let start_inner = pair(1, 0)?;
    let mut z = pair(n, start_inner)?;
    let (remaining, column, suffix) = opened(z)?;
    if remaining != n || column != 1 || suffix != 0 {
        return None;
    }
    let mut done = 0u128;
    while done < n {
        z = update(base, bit_zero, bit_one, z)?;
        done = done.checked_add(1)?;
    }
    Some(z)
}

fn finish(base: u128, bit_zero: u128, bit_one: u128, initial: u128, z: u128) -> Option<u128> {
    let (remaining, column, suffix) = opened(z)?;
    let rendered = render(base, bit_zero, bit_one, initial, remaining)?;
    column.checked_mul(rendered)?.checked_add(suffix)
}

/// Symbol identity is not the tag. Both symbols carry tag 0.
fn colliding_tag(symbol: u8) -> Option<u128> {
    match symbol {
        0 | 1 => Some(0),
        _ => None,
    }
}

fn colliding_one_letter(symbol: u8) -> Option<u128> {
    write(NAME_BASE, 1, &[colliding_tag(symbol)?])
}

fn binary_words() -> Vec<Vec<u128>> {
    let mut words = vec![Vec::new()];
    let mut layer = vec![Vec::new()];
    for _len in 0..NAME_LEN_MAX {
        let mut next = Vec::new();
        for word in &layer {
            for tag in [0u128, 1] {
                let mut child = word.clone();
                child.push(tag);
                next.push(child);
            }
        }
        words.extend(next.iter().cloned());
        layer = next;
    }
    words
}

fn row_cost(census: &Census) -> Option<u32> {
    census
        .bit_rows
        .checked_add(census.canonical_rows)?
        .checked_add(census.render_rows)?
        .checked_add(census.finish_rows)?
        .checked_add(census.name_rows)
}

/// One pass over the comparison class. `None` is a failed check.
pub fn canonical_start_word_census() -> Option<Census> {
    if three_mark_head()? != HEAD {
        return None;
    }
    if name_word_row(0, 1) || name_word_row(NAME_LEN_MAX + 1, NAME_BASE) || canonical_row(CANONICAL_MAX + 1)
    {
        return None;
    }
    let left_symbol = colliding_one_letter(0)?;
    let right_symbol = colliding_one_letter(1)?;
    if left_symbol != right_symbol {
        return None;
    }
    if injective_tag_row(&[colliding_tag(0)?, colliding_tag(1)?], NAME_BASE) {
        return None;
    }
    if !injective_tag_row(&[0, 1], NAME_BASE) {
        return None;
    }

    let mut bit_rows = 0u32;
    let mut recover_rows = 0u32;
    let mut canonical_rows = 0u32;
    let mut render_rows = 0u32;
    let mut finish_rows = 0u32;
    for n32 in 0u32..=32 {
        let n = u128::from(n32);
        if !canonical_row(n) {
            return None;
        }
        if !bits_match(n) {
            return None;
        }
        let listed = bits(n);
        if read_binary(&listed)? != n {
            return None;
        }
        bit_rows = bit_rows.checked_add(1)?;
        recover_rows = recover_rows.checked_add(1)?;

        let cfg = canonical(n);
        if !cfg.left.is_empty() || cfg.state != TAG_STATE || cfg.head != TAG_BOTTOM {
            return None;
        }
        let marks = reversed_bit_marks(n);
        if cfg.right != marks {
            return None;
        }
        let mut expect = vec![TAG_LEND, TAG_STATE, TAG_BOTTOM];
        expect.extend(marks.iter().copied());
        expect.push(TAG_REND);
        let word = cfg_word(&cfg);
        if word != expect {
            return None;
        }
        let head = three_mark_head()?;
        let rendered = render(MARK_BASE, TAG_BIT_ZERO, TAG_BIT_ONE, head, n)?;
        let by_formula = MARK_BASE.checked_mul(rendered)?.checked_add(TAG_REND)?;
        if name_word(MARK_BASE, &word)? != by_formula {
            return None;
        }
        canonical_rows = canonical_rows.checked_add(1)?;

        if n == 0 {
            if rendered != head {
                return None;
            }
        } else {
            let digit = if n % 2 == 0 { TAG_BIT_ZERO } else { TAG_BIT_ONE };
            let smaller = render(MARK_BASE, TAG_BIT_ZERO, TAG_BIT_ONE, head, n / 2)?;
            let recurred = MARK_BASE.checked_mul(smaller)?.checked_add(digit)?;
            if rendered != recurred {
                return None;
            }
        }
        render_rows = render_rows.checked_add(1)?;

        let z = steps(MARK_BASE, TAG_BIT_ZERO, TAG_BIT_ONE, n)?;
        let (remaining, _column, _suffix) = opened(z)?;
        if remaining != 0 {
            return None;
        }
        let finished = finish(MARK_BASE, TAG_BIT_ZERO, TAG_BIT_ONE, head, z)?;
        if finished != rendered {
            return None;
        }
        finish_rows = finish_rows.checked_add(1)?;
    }

    if !injective_tag_row(&[0, 1], NAME_BASE) {
        return None;
    }
    let words = binary_words();
    let mut names = Vec::with_capacity(words.len());
    let mut name_rows = 0u32;
    for word in &words {
        let len = u32::try_from(word.len()).ok()?;
        if !name_word_row(len, NAME_BASE) {
            return None;
        }
        names.push(name_word(NAME_BASE, word)?);
        name_rows = name_rows.checked_add(1)?;
    }
    names.sort_unstable();
    for pair in names.windows(2) {
        if pair[0] == pair[1] {
            return None;
        }
    }

    let census = Census {
        bit_rows,
        recover_rows,
        canonical_rows,
        render_rows,
        finish_rows,
        name_rows,
        numbering_rows: NUMBERING_ROWS,
        machine_rows: MACHINE_ROWS,
        self_halting_rows: SELF_HALTING_ROWS,
        sequencing_rows: SEQUENCING_ROWS,
        cost: 0,
    };
    let cost = row_cost(&census)?;
    if cost != COST
        || census.recover_rows != census.bit_rows
        || census.bit_rows != BIT_ROWS
        || census.canonical_rows != CANONICAL_ROWS
        || census.render_rows != RENDER_ROWS
        || census.finish_rows != FINISH_ROWS
        || census.name_rows != NAME_ROWS
        || census.numbering_rows != 0
        || census.machine_rows != 0
        || census.self_halting_rows != 0
        || census.sequencing_rows != 0
    {
        return None;
    }
    Some(Census { cost, ..census })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_start_word_census_counts() {
        assert!(bits(0).is_empty());
        assert_eq!(bits(1), vec![true]);
        assert_eq!(bits(2), vec![false, true]);
        assert_eq!(read_binary(&bits(32)), Some(32));
        assert_eq!(pair(1, 0), Some(2));
        assert_eq!(unpair(0), Some((0, 0)));
        assert_eq!(unpair(2), Some((1, 0)));
        assert_eq!(three_mark_head(), Some(HEAD));
        assert_eq!(
            name_word(MARK_BASE, &[TAG_LEND, TAG_STATE, TAG_BOTTOM, TAG_REND]),
            Some(MARK_BASE * HEAD + TAG_REND)
        );

        let census = canonical_start_word_census().expect("census arithmetic fits");
        assert_eq!(census.bit_rows, BIT_ROWS);
        assert_eq!(census.recover_rows, BIT_ROWS);
        assert_eq!(census.canonical_rows, CANONICAL_ROWS);
        assert_eq!(census.render_rows, RENDER_ROWS);
        assert_eq!(census.finish_rows, FINISH_ROWS);
        assert_eq!(census.name_rows, NAME_ROWS);
        assert_eq!(CANONICAL_ARGS, BIT_ROWS);
        assert_eq!(census.numbering_rows, NUMBERING_ROWS);
        assert_eq!(census.machine_rows, MACHINE_ROWS);
        assert_eq!(census.self_halting_rows, SELF_HALTING_ROWS);
        assert_eq!(census.sequencing_rows, SEQUENCING_ROWS);
        assert_eq!(census.cost, COST);
    }

    /// An argument above 32 is not a canonical row. Base 1, length 7, a repeated
    /// tag, every numbering, every machine, self-halting, and DER-16223 are not rows.
    #[test]
    fn canonical_start_word_outside_rows_are_not_counted() {
        assert!(canonical_row(CANONICAL_MAX));
        assert!(!canonical_row(CANONICAL_MAX + 1));

        assert!(name_word_row(NAME_LEN_MAX, NAME_BASE));
        assert!(!name_word_row(NAME_LEN_MAX + 1, NAME_BASE));
        assert!(!name_word_row(0, 1));

        assert!(injective_tag_row(&[0, 1], NAME_BASE));
        assert!(!injective_tag_row(&[0, 0], NAME_BASE));
        assert_eq!(colliding_one_letter(0), colliding_one_letter(1));

        let census = canonical_start_word_census().expect("census arithmetic fits");
        assert_eq!(census.numbering_rows, 0);
        assert_eq!(census.machine_rows, 0);
        assert_eq!(census.self_halting_rows, 0);
        assert_eq!(census.sequencing_rows, 0);
        assert_eq!(census.cost, COST);
        assert_ne!(census.cost, 0);
    }

    #[test]
    fn canonical_root_preserves_literal_small_shell_boundaries() {
        for (code, expected) in [
            (0, (0, 0)), (1, (0, 1)), (2, (1, 0)), (3, (1, 1)),
            (4, (0, 2)), (8, (2, 2)), (9, (0, 3)), (15, (3, 3)), (16, (0, 4)),
        ] {
            assert_eq!(unpair(code), Some(expected));
        }
    }

    #[test]
    fn canonical_root_keeps_wide_inputs_and_checked_upper_shell_refusal() {
        let root = 1u128 << 63;
        let square = 1u128 << 126;
        assert_eq!(unpair(square - 1), Some((root - 1, root - 1)));
        assert_eq!(unpair(square), Some((0, root)));
        assert_eq!(unpair(square + root), Some((root, 0)));
        assert_eq!(unpair(square + 2 * root), Some((root, root)));
        let last_root = u128::from(u64::MAX);
        let last_square = last_root * last_root;
        assert_eq!(unpair(last_square - 1), Some((last_root - 1, last_root - 1)));
        assert_eq!(unpair(last_square), None);
        assert_eq!(unpair(u128::MAX), None);
    }

}
