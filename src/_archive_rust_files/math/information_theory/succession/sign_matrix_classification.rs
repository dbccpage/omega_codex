//! DER-16218 (`SIGNMATRIXCLASSIFICATION`).
//!
//! Finite census of `fm/lean/Math/WitnessedDifference/SignMatrixClassification.lean`.
//! `MixingClassification.lean` is unchanged, and so is the classification
//! file. `classification` and `exists_iff_orthogonal` stay in Lean for every
//! `n` at least 2 and every nonnegative readout. Nonnegativity of `qf` on
//! every integer pair stays in Lean. This census does not list every readout,
//! every `n`, or every integer state. The multiplier is the pair `(p, q)`.
//! No floating value is formed. Overflow is a failed check, not a wrapped
//! success.
//!
//! Task: on the exhaustive sign class at orders 2 and 3, count orthogonal
//! matrices by every column dot. On each orthogonal matrix, check the image
//! dot on every pair of vectors with coordinates in `{-1, 0, 1}`, and check
//! that `u i z = z.1 * z.1` keeps weight at `(p, q) = (n, 1)` on every state
//! whose coordinates lie in `{-1, 0, 1} × {-1, 0, 1}`. On one non-orthogonal
//! sign matrix, exhibit a column pair whose dot is wrong and one state in
//! that box where this readout fails. For coefficients `a, d, c` each in
//! `{-2, -1, 0, 1, 2}`, check `0 ≤ a`, `0 ≤ c`, and `d*d ≤ 4*a*c`, and
//! evaluate `qf` only at `(1, 0)`, `(0, 1)`, and `(d, -2*a)`. Recompute every
//! column dot of `lowThreeSigns` at 4 and at 8.
//!
//! Comparison class: all 16 sign matrices of order 2 and all 512 of order 3.
//! Vectors at those orders have coordinates in `{-1, 0, 1}`. States have each
//! coordinate in `{-1, 0, 1} × {-1, 0, 1}`. Coefficient triples are the 125
//! triples from `{-2, -1, 0, 1, 2}`. `lowThreeSigns` is one matrix of order 4
//! and one of order 8, not the sign class. Order 1 is not a row. An entry
//! other than `1` or `-1` is not a sign row. A sign matrix of order 4 or 8
//! is not a row.
//!
//! Cost: 16 + 512 sign matrices; 64 + 4608 column dots; 8 orthogonal matrices
//! at order 2 and 0 at order 3; 648 image-dot pairs at order 2 and 0 at
//! order 3; 648 weight states at order 2 and 0 at order 3; 125 coefficient
//! triples and 375 quadratic values; 16 + 64 Sylvester column dots. The
//! second coordinate of each visited state is read. Its raw digit sum on the
//! order-2 box is 1296. The order-3 sum is 0 because no orthogonal matrix
//! is visited there.

/// Exhaustive sign orders. Order 1 is not a row. Orders 4 and 8 are not rows.
pub const ORDER_2: u32 = 2;
pub const ORDER_3: u32 = 3;

/// Sign matrices of order 2. `2^4`.
pub const SIGN_MATRICES_2: u32 = 16;

/// Sign matrices of order 3. `2^9`.
pub const SIGN_MATRICES_3: u32 = 512;

/// Column dots at order 2. `16 * 4`.
pub const COLUMN_DOTS_2: u32 = 64;

/// Column dots at order 3. `512 * 9`.
pub const COLUMN_DOTS_3: u32 = 4_608;

/// Orthogonal sign matrices at order 2.
pub const ORTHOGONAL_2: u32 = 8;

/// Orthogonal sign matrices at order 3.
pub const ORTHOGONAL_3: u32 = 0;

/// Image-dot pairs checked at order 2. `8 * 9 * 9`.
pub const IMAGE_PAIRS_2: u32 = 648;

/// Image-dot pairs checked at order 3.
pub const IMAGE_PAIRS_3: u32 = 0;

/// Weight states checked at order 2. `8 * 9^2`.
pub const WEIGHT_STATES_2: u32 = 648;

/// Weight states checked at order 3.
pub const WEIGHT_STATES_3: u32 = 0;

/// Sum of the raw second-coordinate digits read at order 2.
pub const SECOND_DIGIT_SUM_2: i128 = 1_296;

/// Sum of the raw second-coordinate digits read at order 3.
pub const SECOND_DIGIT_SUM_3: i128 = 0;

/// Coefficient triples with each of `a`, `d`, and `c` in `-2..=2`.
pub const COEFFICIENT_TRIPLES: u32 = 125;

/// Triples that meet `0 ≤ a`, `0 ≤ c`, and `d*d ≤ 4*a*c`.
pub const PSD_TRIPLES: u32 = 25;

/// Quadratic values. Three points on each of the 125 triples.
pub const QF_EVALUATIONS: u32 = 375;

/// Triples whose three sampled values are nonnegative and whose inequalities fail.
pub const THREE_POINT_NOT_PSD: u32 = 12;

/// Column dots of `lowThreeSigns` at order 4. `4 * 4`.
pub const SYLVESTER_DOTS_4: u32 = 16;

/// Column dots of `lowThreeSigns` at order 8. `8 * 8`.
pub const SYLVESTER_DOTS_8: u32 = 64;

/// Column dot of the all-ones witness, columns 0 and 1.
pub const WITNESS_DOT: i128 = 2;

/// Sum of squares of the image first coordinates at the witness state.
pub const WITNESS_LEFT: i128 = 8;

/// Sum of squares of the state first coordinates at the witness state.
pub const WITNESS_RIGHT: i128 = 2;

/// Witness multiplier `p`. The pair is `(2, 1)`.
pub const WITNESS_P: i128 = 2;

/// Witness multiplier `q`.
pub const WITNESS_Q: i128 = 1;

const COEFFS: [i128; 5] = [-2, -1, 0, 1, 2];

/// Multiplier pair `(p, q)`. Never a float.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Multiplier {
    pub p: i128,
    pub q: i128,
}

/// Counts from one pass. `None` means overflow or a failed identity.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Census {
    pub matrices_2: u32,
    pub matrices_3: u32,
    pub column_dots_2: u32,
    pub column_dots_3: u32,
    pub orthogonal_2: u32,
    pub orthogonal_3: u32,
    pub image_pairs_2: u32,
    pub image_pairs_3: u32,
    pub weight_states_2: u32,
    pub weight_states_3: u32,
    pub second_digit_sum_2: i128,
    pub second_digit_sum_3: i128,
    pub coefficient_triples: u32,
    pub psd_triples: u32,
    pub qf_evaluations: u32,
    pub three_point_not_psd: u32,
    pub sylvester_dots_4: u32,
    pub sylvester_dots_8: u32,
    pub sylvester_4_orthogonal: bool,
    pub sylvester_8_orthogonal: bool,
    pub witness_dot: i128,
    pub witness_left: i128,
    pub witness_right: i128,
    pub witness_p: i128,
    pub witness_q: i128,
    pub witness_weight_fails: bool,
    pub other_readouts_ruled_out: bool,
    pub gap_a: i128,
    pub gap_d: i128,
    pub gap_c: i128,
    pub gap_q1: i128,
    pub gap_q2: i128,
    pub gap_q3: i128,
    pub gap_qf_nonnegative: bool,
    pub gap_psd: bool,
    pub order_1_rows: u32,
    pub exhaustive_4: u32,
    pub exhaustive_8: u32,
    pub nonsign_rows: u32,
    pub every_readout: bool,
    pub every_n: bool,
    pub every_integer_state: bool,
}

/// `n = 2` or `n = 3` only.
pub fn exhaustive_sign_order(n: u32) -> bool {
    n == ORDER_2 || n == ORDER_3
}

/// `2^(n*n)` for an exhaustive sign order. Any other order is not a row.
pub fn sign_class_size(n: u32) -> Option<u32> {
    if !exhaustive_sign_order(n) {
        return None;
    }
    let bits = n.checked_mul(n)?;
    1u32.checked_shl(bits)
}

/// Every entry is `1` or `-1`, and the row is nonempty.
pub fn admits_sign_entries(entries: &[i128]) -> bool {
    !entries.is_empty() && entries.iter().all(|e| *e == 1 || *e == -1)
}

/// An exhaustive sign row has order 2 or 3 and `n * n` sign entries.
pub fn exhaustive_sign_row(n: u32, entries: &[i128]) -> bool {
    let Some(bits) = n.checked_mul(n) else {
        return false;
    };
    exhaustive_sign_order(n) && entries.len() == bits as usize && admits_sign_entries(entries)
}

/// `(p, q) = (n, 1)` for `n ≥ 2`. Order 1 is refused.
pub fn weight_multiplier(n: u32) -> Option<Multiplier> {
    if n < 2 {
        return None;
    }
    Some(Multiplier {
        p: i128::from(n),
        q: 1,
    })
}

fn pow_u32(base: u32, exp: u32) -> Option<u32> {
    let mut acc = 1u32;
    for _ in 0..exp {
        acc = acc.checked_mul(base)?;
    }
    Some(acc)
}

/// Bit `i * n + j` set means entry `-1`. Clear means `1`.
fn entry(n: u32, mask: u32, i: u32, j: u32) -> Option<i128> {
    let bit = i.checked_mul(n)?.checked_add(j)?;
    if bit >= 32 {
        return None;
    }
    if ((mask >> bit) & 1) == 1 {
        Some(-1)
    } else {
        Some(1)
    }
}

fn column_dot(n: u32, mask: u32, j: u32, k: u32) -> Option<i128> {
    let mut acc = 0i128;
    for i in 0..n {
        let prod = entry(n, mask, i, j)?.checked_mul(entry(n, mask, i, k)?)?;
        acc = acc.checked_add(prod)?;
    }
    Some(acc)
}

fn apply_row(n: u32, mask: u32, v: &[i128; 3], i: u32) -> Option<i128> {
    let mut acc = 0i128;
    for j in 0..n {
        let prod = entry(n, mask, i, j)?.checked_mul(v[j as usize])?;
        acc = acc.checked_add(prod)?;
    }
    Some(acc)
}

fn image(n: u32, mask: u32, v: &[i128; 3]) -> Option<[i128; 3]> {
    let mut out = [0i128; 3];
    for i in 0..n {
        out[i as usize] = apply_row(n, mask, v, i)?;
    }
    Some(out)
}

fn dot_n(n: u32, u: &[i128; 3], v: &[i128; 3]) -> Option<i128> {
    let mut acc = 0i128;
    for i in 0..n {
        acc = acc.checked_add(u[i as usize].checked_mul(v[i as usize])?)?;
    }
    Some(acc)
}

fn fill_vector(mut index: u32, n: u32, out: &mut [i128; 3]) -> Option<()> {
    for i in 0..n {
        let digit = index % 3;
        index /= 3;
        out[i as usize] = i128::from(digit) - 1;
    }
    for i in n..3 {
        out[i as usize] = 0;
    }
    if index != 0 {
        return None;
    }
    Some(())
}

/// First coordinates in `xs`. Returns the sum of the raw second-coordinate digits.
fn fill_state(mut index: u32, n: u32, xs: &mut [i128; 3]) -> Option<i128> {
    let mut digit_sum = 0i128;
    for s in 0..n {
        let x_digit = index % 3;
        index /= 3;
        let y_digit = index % 3;
        index /= 3;
        xs[s as usize] = i128::from(x_digit) - 1;
        digit_sum = digit_sum.checked_add(i128::from(y_digit))?;
    }
    for s in n..3 {
        xs[s as usize] = 0;
    }
    if index != 0 {
        return None;
    }
    Some(digit_sum)
}

fn square_sums(n: u32, mask: u32, xs: &[i128; 3]) -> Option<(i128, i128)> {
    let mut left = 0i128;
    let mut right = 0i128;
    for i in 0..n {
        let image_i = apply_row(n, mask, xs, i)?;
        left = left.checked_add(image_i.checked_mul(image_i)?)?;
        let x = xs[i as usize];
        right = right.checked_add(x.checked_mul(x)?)?;
    }
    Some((left, right))
}

fn check_images(n: u32, mask: u32) -> Option<u32> {
    let len = pow_u32(3, n)?;
    let scale = i128::from(n);
    let mut pairs = 0u32;
    for a in 0..len {
        let mut u = [0i128; 3];
        fill_vector(a, n, &mut u)?;
        for b in 0..len {
            let mut v = [0i128; 3];
            fill_vector(b, n, &mut v)?;
            let tu = image(n, mask, &u)?;
            let tv = image(n, mask, &v)?;
            let left = dot_n(n, &tu, &tv)?;
            let right = scale.checked_mul(dot_n(n, &u, &v)?)?;
            if left != right {
                return None;
            }
            pairs = pairs.checked_add(1)?;
        }
    }
    Some(pairs)
}

fn check_weights(n: u32, mask: u32) -> Option<(u32, i128)> {
    let len = pow_u32(9, n)?;
    let mult = weight_multiplier(n)?;
    let mut states = 0u32;
    let mut digits = 0i128;
    for index in 0..len {
        let mut xs = [0i128; 3];
        digits = digits.checked_add(fill_state(index, n, &mut xs)?)?;
        let (left, right) = square_sums(n, mask, &xs)?;
        let scaled_left = mult.q.checked_mul(left)?;
        let scaled_right = mult.p.checked_mul(right)?;
        if scaled_left != scaled_right {
            return None;
        }
        states = states.checked_add(1)?;
    }
    Some((states, digits))
}

struct OrderScan {
    matrices: u32,
    dots: u32,
    orthogonal: u32,
    image_pairs: u32,
    weight_states: u32,
    second_digit_sum: i128,
}

fn scan_order(n: u32, with_box: bool) -> Option<OrderScan> {
    let matrices = sign_class_size(n)?;
    let mut dots = 0u32;
    let mut orthogonal = 0u32;
    let mut image_pairs = 0u32;
    let mut weight_states = 0u32;
    let mut second_digit_sum = 0i128;
    for mask in 0..matrices {
        let mut ok = true;
        for j in 0..n {
            for k in 0..n {
                let dot = column_dot(n, mask, j, k)?;
                let expected = if j == k { i128::from(n) } else { 0 };
                if dot != expected {
                    ok = false;
                }
                dots = dots.checked_add(1)?;
            }
        }
        for i in 0..n {
            for j in 0..n {
                let value = entry(n, mask, i, j)?;
                if value != 1 && value != -1 {
                    return None;
                }
            }
        }
        if ok {
            if with_box {
                image_pairs = image_pairs.checked_add(check_images(n, mask)?)?;
                let (states, digits) = check_weights(n, mask)?;
                weight_states = weight_states.checked_add(states)?;
                second_digit_sum = second_digit_sum.checked_add(digits)?;
            }
            orthogonal = orthogonal.checked_add(1)?;
        }
    }
    if with_box {
        let vectors = pow_u32(3, n)?;
        let per_pairs = vectors.checked_mul(vectors)?;
        let expected_pairs = orthogonal.checked_mul(per_pairs)?;
        let states = pow_u32(9, n)?;
        let expected_states = orthogonal.checked_mul(states)?;
        let expected_digits = i128::from(orthogonal)
            .checked_mul(i128::from(n))?
            .checked_mul(i128::from(states))?;
        if image_pairs != expected_pairs
            || weight_states != expected_states
            || second_digit_sum != expected_digits
        {
            return None;
        }
    }
    Some(OrderScan {
        matrices,
        dots,
        orthogonal,
        image_pairs,
        weight_states,
        second_digit_sum,
    })
}

/// Matrices, column dots, and orthogonal count. Does not scan the state box.
pub fn orthogonal_sign_count(n: u32) -> Option<(u32, u32, u32)> {
    let scan = scan_order(n, false)?;
    Some((scan.matrices, scan.dots, scan.orthogonal))
}

/// Entry of `lowThreeSigns`: even parity of the low three bits of `i & j`.
fn low_three_sign(i: u32, j: u32) -> i128 {
    let v = i & j;
    let parity = (v % 2) + ((v / 2) % 2) + ((v / 4) % 2);
    if parity % 2 == 0 {
        1
    } else {
        -1
    }
}

/// Every column dot of one Sylvester matrix. Orders 4 and 8 only.
pub fn sylvester_column_dots(n: u32) -> Option<(bool, u32)> {
    if n != 4 && n != 8 {
        return None;
    }
    let mut dots = 0u32;
    let mut orthogonal = true;
    let target = i128::from(n);
    for j in 0..n {
        for k in 0..n {
            let mut acc = 0i128;
            for i in 0..n {
                let left = low_three_sign(i, j);
                let right = low_three_sign(i, k);
                if left != 1 && left != -1 {
                    return None;
                }
                acc = acc.checked_add(left.checked_mul(right)?)?;
            }
            let expected = if j == k { target } else { 0 };
            if acc != expected {
                orthogonal = false;
            }
            dots = dots.checked_add(1)?;
        }
    }
    Some((orthogonal, dots))
}

fn qf(a: i128, d: i128, c: i128, x: i128, y: i128) -> Option<i128> {
    let xx = x.checked_mul(x)?;
    let yy = y.checked_mul(y)?;
    let xy = x.checked_mul(y)?;
    a.checked_mul(xx)?
        .checked_add(d.checked_mul(xy)?)?
        .checked_add(c.checked_mul(yy)?)
}

fn is_psd(a: i128, d: i128, c: i128) -> Option<bool> {
    let dd = d.checked_mul(d)?;
    let four_ac = a.checked_mul(c)?.checked_mul(4)?;
    Some(a >= 0 && c >= 0 && dd <= four_ac)
}

fn witness(census: &mut Census) -> Option<()> {
    let n = ORDER_2;
    let mask = 0u32;
    for i in 0..n {
        for j in 0..n {
            if entry(n, mask, i, j)? != 1 {
                return None;
            }
        }
    }
    let dot00 = column_dot(n, mask, 0, 0)?;
    let dot01 = column_dot(n, mask, 0, 1)?;
    if dot00 != i128::from(n) || dot01 == 0 {
        return None;
    }
    let xs = [1i128, 1, 0];
    let (left, right) = square_sums(n, mask, &xs)?;
    let mult = weight_multiplier(n)?;
    let scaled_left = mult.q.checked_mul(left)?;
    let scaled_right = mult.p.checked_mul(right)?;
    if scaled_left == scaled_right {
        return None;
    }
    census.witness_dot = dot01;
    census.witness_left = left;
    census.witness_right = right;
    census.witness_p = mult.p;
    census.witness_q = mult.q;
    census.witness_weight_fails = true;
    census.other_readouts_ruled_out = false;
    Some(())
}

fn coefficients(census: &mut Census) -> Option<()> {
    let mut triples = 0u32;
    let mut psd_count = 0u32;
    let mut evals = 0u32;
    let mut not_psd = 0u32;
    let mut saw_gap = false;
    for a in COEFFS {
        for d in COEFFS {
            for c in COEFFS {
                let psd = is_psd(a, d, c)?;
                let y = a.checked_mul(-2)?;
                let q1 = qf(a, d, c, 1, 0)?;
                let q2 = qf(a, d, c, 0, 1)?;
                let q3 = qf(a, d, c, d, y)?;
                evals = evals.checked_add(3)?;
                if psd {
                    if q1 < 0 || q2 < 0 || q3 < 0 {
                        return None;
                    }
                    psd_count = psd_count.checked_add(1)?;
                }
                if !psd && q1 >= 0 && q2 >= 0 && q3 >= 0 {
                    not_psd = not_psd.checked_add(1)?;
                }
                if a == 0 && d == -2 && c == 0 {
                    if psd || q1 < 0 || q2 < 0 || q3 < 0 {
                        return None;
                    }
                    saw_gap = true;
                    census.gap_a = a;
                    census.gap_d = d;
                    census.gap_c = c;
                    census.gap_q1 = q1;
                    census.gap_q2 = q2;
                    census.gap_q3 = q3;
                    census.gap_qf_nonnegative = true;
                    census.gap_psd = false;
                }
                triples = triples.checked_add(1)?;
            }
        }
    }
    if !saw_gap {
        return None;
    }
    census.coefficient_triples = triples;
    census.psd_triples = psd_count;
    census.qf_evaluations = evals;
    census.three_point_not_psd = not_psd;
    Some(())
}

fn refused_rows(census: &mut Census) -> Option<()> {
    if sign_class_size(1).is_some()
        || sign_class_size(4).is_some()
        || sign_class_size(8).is_some()
        || exhaustive_sign_order(1)
        || exhaustive_sign_order(4)
        || exhaustive_sign_order(8)
    {
        return None;
    }
    if admits_sign_entries(&[0])
        || admits_sign_entries(&[2])
        || admits_sign_entries(&[1, -1, 0])
        || exhaustive_sign_row(1, &[1])
        || exhaustive_sign_row(4, &[1, -1, 1, -1])
    {
        return None;
    }
    census.order_1_rows = 0;
    census.exhaustive_4 = 0;
    census.exhaustive_8 = 0;
    census.nonsign_rows = 0;
    census.every_readout = false;
    census.every_n = false;
    census.every_integer_state = false;
    Some(())
}

/// One pass over the comparison class. `None` means overflow or a failed identity.
pub fn sign_matrix_classification_census() -> Option<Census> {
    let mut census = Census {
        matrices_2: 0,
        matrices_3: 0,
        column_dots_2: 0,
        column_dots_3: 0,
        orthogonal_2: 0,
        orthogonal_3: 0,
        image_pairs_2: 0,
        image_pairs_3: 0,
        weight_states_2: 0,
        weight_states_3: 0,
        second_digit_sum_2: 0,
        second_digit_sum_3: 0,
        coefficient_triples: 0,
        psd_triples: 0,
        qf_evaluations: 0,
        three_point_not_psd: 0,
        sylvester_dots_4: 0,
        sylvester_dots_8: 0,
        sylvester_4_orthogonal: false,
        sylvester_8_orthogonal: false,
        witness_dot: 0,
        witness_left: 0,
        witness_right: 0,
        witness_p: 0,
        witness_q: 0,
        witness_weight_fails: false,
        other_readouts_ruled_out: true,
        gap_a: 0,
        gap_d: 0,
        gap_c: 0,
        gap_q1: 0,
        gap_q2: 0,
        gap_q3: 0,
        gap_qf_nonnegative: false,
        gap_psd: true,
        order_1_rows: 1,
        exhaustive_4: 1,
        exhaustive_8: 1,
        nonsign_rows: 1,
        every_readout: true,
        every_n: true,
        every_integer_state: true,
    };
    let order2 = scan_order(ORDER_2, true)?;
    let order3 = scan_order(ORDER_3, true)?;
    census.matrices_2 = order2.matrices;
    census.column_dots_2 = order2.dots;
    census.orthogonal_2 = order2.orthogonal;
    census.image_pairs_2 = order2.image_pairs;
    census.weight_states_2 = order2.weight_states;
    census.second_digit_sum_2 = order2.second_digit_sum;
    census.matrices_3 = order3.matrices;
    census.column_dots_3 = order3.dots;
    census.orthogonal_3 = order3.orthogonal;
    census.image_pairs_3 = order3.image_pairs;
    census.weight_states_3 = order3.weight_states;
    census.second_digit_sum_3 = order3.second_digit_sum;
    witness(&mut census)?;
    coefficients(&mut census)?;
    let (ok4, dots4) = sylvester_column_dots(4)?;
    let (ok8, dots8) = sylvester_column_dots(8)?;
    if !ok4 || !ok8 {
        return None;
    }
    census.sylvester_4_orthogonal = ok4;
    census.sylvester_8_orthogonal = ok8;
    census.sylvester_dots_4 = dots4;
    census.sylvester_dots_8 = dots8;
    refused_rows(&mut census)?;
    if census.other_readouts_ruled_out
        || census.every_readout
        || census.every_n
        || census.every_integer_state
        || census.order_1_rows != 0
        || census.exhaustive_4 != 0
        || census.exhaustive_8 != 0
        || census.nonsign_rows != 0
        || census.gap_psd
        || !census.gap_qf_nonnegative
        || !census.witness_weight_fails
    {
        return None;
    }
    Some(census)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sign_matrix_classification_census_counts() {
        assert_eq!(
            orthogonal_sign_count(ORDER_2).expect("order 2"),
            (SIGN_MATRICES_2, COLUMN_DOTS_2, ORTHOGONAL_2)
        );
        assert_eq!(
            orthogonal_sign_count(ORDER_3).expect("order 3"),
            (SIGN_MATRICES_3, COLUMN_DOTS_3, ORTHOGONAL_3)
        );
        assert_eq!(sign_class_size(ORDER_2), Some(SIGN_MATRICES_2));
        assert_eq!(sign_class_size(ORDER_3), Some(SIGN_MATRICES_3));

        let census = sign_matrix_classification_census().expect("census identities hold");
        assert_eq!(census.matrices_2, SIGN_MATRICES_2);
        assert_eq!(census.matrices_3, SIGN_MATRICES_3);
        assert_eq!(census.column_dots_2, COLUMN_DOTS_2);
        assert_eq!(census.column_dots_3, COLUMN_DOTS_3);
        assert_eq!(census.orthogonal_2, ORTHOGONAL_2);
        assert_eq!(census.orthogonal_3, ORTHOGONAL_3);
        assert_eq!(census.image_pairs_2, IMAGE_PAIRS_2);
        assert_eq!(census.image_pairs_3, IMAGE_PAIRS_3);
        assert_eq!(census.weight_states_2, WEIGHT_STATES_2);
        assert_eq!(census.weight_states_3, WEIGHT_STATES_3);
        assert_eq!(census.second_digit_sum_2, SECOND_DIGIT_SUM_2);
        assert_eq!(census.second_digit_sum_3, SECOND_DIGIT_SUM_3);
        assert_eq!(census.coefficient_triples, COEFFICIENT_TRIPLES);
        assert_eq!(census.psd_triples, PSD_TRIPLES);
        assert_eq!(census.qf_evaluations, QF_EVALUATIONS);
        assert_eq!(census.three_point_not_psd, THREE_POINT_NOT_PSD);
        assert_eq!(census.sylvester_dots_4, SYLVESTER_DOTS_4);
        assert_eq!(census.sylvester_dots_8, SYLVESTER_DOTS_8);
        assert!(census.sylvester_4_orthogonal);
        assert!(census.sylvester_8_orthogonal);
        assert_eq!(census.witness_dot, WITNESS_DOT);
        assert_eq!(census.witness_left, WITNESS_LEFT);
        assert_eq!(census.witness_right, WITNESS_RIGHT);
        assert_eq!(census.witness_p, WITNESS_P);
        assert_eq!(census.witness_q, WITNESS_Q);
        assert_ne!(
            census.witness_q.checked_mul(census.witness_left),
            census.witness_p.checked_mul(census.witness_right)
        );
        assert!(census.witness_weight_fails);
        assert!(!census.other_readouts_ruled_out);
        assert_eq!((census.gap_a, census.gap_d, census.gap_c), (0, -2, 0));
        assert_eq!((census.gap_q1, census.gap_q2, census.gap_q3), (0, 0, 0));
        assert!(census.gap_qf_nonnegative);
        assert!(!census.gap_psd);
        assert_eq!(weight_multiplier(ORDER_2), Some(Multiplier { p: 2, q: 1 }));
        assert_eq!(weight_multiplier(ORDER_3), Some(Multiplier { p: 3, q: 1 }));
        assert_eq!(weight_multiplier(1), None);
    }

    /// Order 1, a non-sign entry, and the sign classes of orders 4 and 8 are not rows.
    #[test]
    fn sign_matrix_outside_rows_are_not_counted() {
        assert!(exhaustive_sign_order(ORDER_2));
        assert!(exhaustive_sign_order(ORDER_3));
        assert!(!exhaustive_sign_order(1));
        assert!(!exhaustive_sign_order(4));
        assert!(!exhaustive_sign_order(8));
        assert_eq!(sign_class_size(1), None);
        assert_eq!(sign_class_size(4), None);
        assert_eq!(sign_class_size(8), None);
        assert_eq!(sylvester_column_dots(2), None);
        assert!(!admits_sign_entries(&[]));
        assert!(!admits_sign_entries(&[0]));
        assert!(!admits_sign_entries(&[2]));
        assert!(!admits_sign_entries(&[1, -1, 0, 1]));
        assert!(admits_sign_entries(&[1]));
        assert!(admits_sign_entries(&[1, -1, 1, -1]));
        assert!(!exhaustive_sign_row(1, &[1]));
        assert!(!exhaustive_sign_row(2, &[1, 0, 1, -1]));
        assert!(exhaustive_sign_row(2, &[1, 1, 1, 1]));
        assert!(!exhaustive_sign_row(4, &[1, -1, 1, -1]));
        assert!(!exhaustive_sign_row(8, &[1, -1]));
        let census = sign_matrix_classification_census().expect("census identities hold");
        assert_eq!(census.order_1_rows, 0);
        assert_eq!(census.exhaustive_4, 0);
        assert_eq!(census.exhaustive_8, 0);
        assert_eq!(census.nonsign_rows, 0);
        assert!(!census.every_readout);
        assert!(!census.every_n);
        assert!(!census.every_integer_state);
        assert!(!census.other_readouts_ruled_out);
    }
}
