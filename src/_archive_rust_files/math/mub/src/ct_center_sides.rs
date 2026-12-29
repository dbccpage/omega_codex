// SPDX-License-Identifier: Apache-2.0
//! Certify the six side phases at each chart center by a contraction on a rational cube.
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};

fn reciprocal_power(power: u32) -> Q {
    Q::new(BigInt::one(), BigInt::one() << power)
}

pub(super) fn cis(angle: &Q) -> Result<(Q, Q), String> {
    if angle.abs() > Q::from_integer(8.into()) {
        return Err("angle outside the certified Taylor range".into());
    }
    let scale: BigInt = BigInt::one() << 90u32;
    let mut real: BigInt = scale.clone();
    let mut imag = BigInt::zero();
    for order in (1..=80).rev() {
        let denominator = angle.denom() * order;
        let next_imag = &real * angle.numer() / &denominator;
        real = &scale - imag * angle.numer() / denominator;
        imag = next_imag;
    }
    Ok((Q::new(real, scale.clone()), Q::new(imag, scale)))
}

pub(super) fn inverse(mut rows: Vec<Vec<Q>>) -> Option<Vec<Vec<Q>>> {
    let n = rows.len();
    for (i, row) in rows.iter_mut().enumerate() {
        row.extend((0..n).map(|j| if i == j { Q::one() } else { Q::zero() }));
    }
    for j in 0..n {
        let pivot = (j..n).find(|&i| !rows[i][j].is_zero())?;
        rows.swap(j, pivot);
        let diagonal = rows[j][j].clone();
        for entry in &mut rows[j] {
            *entry /= &diagonal;
        }
        let pivot_row = rows[j].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            if i != j {
                let factor = row[j].clone();
                for (value, pivot) in row.iter_mut().zip(&pivot_row) {
                    *value -= &factor * pivot;
                }
            }
        }
    }
    Some(rows.into_iter().map(|row| row[n..].to_vec()).collect())
}

fn side_contracts(top: &[Q], bottom: &[Q]) -> Result<bool, String> {
    let mut jac = vec![vec![Q::zero(); 6]; 6];
    let mut residual = Q::zero();
    for (eq, (a, b)) in [(1, 0), (0, 1), (1, -1)].into_iter().enumerate() {
        let weight = [Q::from_integer(a.into()), Q::from_integer(b.into())];
        let mut real = Q::zero();
        let mut imag = Q::zero();
        for j in 0..6 {
            let (cos, sin) = cis(&(&weight[0] * &top[j] + &weight[1] * &bottom[j]))?;
            real += &cos;
            imag += &sin;
            if j >= 3 {
                for (block, w) in weight.iter().enumerate() {
                    let col = j - 3 + 3 * block;
                    jac[2 * eq][col] = -w * &sin;
                    jac[2 * eq + 1][col] = w * &cos;
                }
            }
        }
        residual = residual.max(real.abs()).max(imag.abs());
    }
    let Some(inv) = inverse(jac) else {
        return Ok(false);
    };
    let norm: Q = inv
        .iter()
        .map(|r| r.iter().map(Q::abs).sum())
        .max()
        .unwrap_or_default();
    let h = reciprocal_power(32);
    let eps = reciprocal_power(72);
    let six = Q::from_integer(6.into());
    let field_error = residual + &six * &eps;
    let derivative_error = six * (&h + &h + eps);
    Ok(norm * (field_error + derivative_error * &h) < h)
}

type Complex = (Q, Q);

fn product(left: &Complex, right: &Complex) -> Complex {
    (
        &left.0 * &right.0 - &left.1 * &right.1,
        &left.0 * &right.1 + &left.1 * &right.0,
    )
}

fn oriented(top: &[Q], bottom: &[Q], sign: i32) -> Result<bool, String> {
    let entries = top[3..]
        .iter()
        .chain(&bottom[3..])
        .map(cis)
        .collect::<Result<Vec<_>, _>>()?;
    let mut det = (Q::zero(), Q::zero());
    let mut perm = det.clone();
    for j in 0..3 {
        for k in 0..3 {
            if j == k {
                continue;
            }
            let term = product(&entries[j], &entries[3 + k]);
            perm.0 += &term.0;
            perm.1 += &term.1;
            // (3-j-k, j, k) is even exactly when k follows j cyclically.
            if k == (j + 1) % 3 {
                det.0 += term.0;
                det.1 += term.1;
            } else {
                det.0 -= term.0;
                det.1 -= term.1;
            }
        }
    }
    let mut signature = product(&perm, &product(&det, &det));
    for (re, im) in entries {
        signature = product(&signature, &(re, -im));
    }
    let bound = Q::from_integer((216 * 24).into()) * (reciprocal_power(32) + reciprocal_power(71));
    Ok(signature.1 * Q::from_integer(sign.into()) > bound)
}

pub fn verify(theta: &[Q], phases: &[Q; 36], sign: i32) -> Result<bool, String> {
    if !matches!(sign, -1 | 1) {
        return Ok(false);
    }
    for transposed in [false, true] {
        let index = |i, j| if transposed { j * 6 + i } else { i * 6 + j };
        let mut rows = Vec::new();
        for i in 1..=2 {
            let mut row = vec![Q::zero()];
            for j in 1..=2 {
                let (a, b) = if transposed { (j, i) } else { (i, j) };
                row.push(theta[2 * (a - 1) + b - 1].clone());
            }
            for j in 3..6 {
                row.push(
                    &phases[index(i, j)] - &phases[index(i, 0)] - &phases[index(0, j)] + &phases[0],
                );
            }
            rows.push(row);
        }
        if !side_contracts(&rows[0], &rows[1])?
            || !oriented(&rows[0], &rows[1], if transposed { -sign } else { sign })?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Enclose the lower-right block determined by the two certified center sides.
pub fn center_completion(theta: &[Q], phases: &[Q; 36]) -> Result<bool, String> {
    let mut rows = Vec::with_capacity(6);
    for i in 0..6 {
        let mut row = Vec::with_capacity(6);
        for j in 0..6 {
            let phase = if (1..3).contains(&i) && (1..3).contains(&j) {
                theta[2 * (i - 1) + j - 1].clone()
            } else {
                &phases[6 * i + j] - &phases[6 * i] - &phases[j] + &phases[0]
            };
            row.push(cis(&phase)?);
        }
        rows.push(row);
    }
    let mut det = (Q::zero(), Q::zero());
    for j in 0..3 {
        let next = (j + 1) % 3;
        let prev = (j + 2) % 3;
        let plus = product(&rows[1][3 + next], &rows[2][3 + prev]);
        let minus = product(&rows[1][3 + prev], &rows[2][3 + next]);
        det.0 += plus.0 - minus.0;
        det.1 += plus.1 - minus.1;
    }
    let error = (reciprocal_power(32) + reciprocal_power(71)) * Q::from_integer(18.into());
    let det_lower = det.0.abs().max(det.1.abs()) - &error;
    if det_lower <= Q::zero() {
        return Ok(false);
    }
    let limit = det_lower * reciprocal_power(22);
    for lower in &rows[3..] {
        for upper in &rows[..3] {
            let mut re = Q::zero();
            let mut im = Q::zero();
            for ((a, b), (x, y)) in lower.iter().zip(upper) {
                re += a * x + b * y;
                im += b * x - a * y;
            }
            let residual = re.abs() + im.abs() + &error;
            if residual * Q::from_integer(6.into()) >= limit {
                return Ok(false);
            }
        }
    }
    Ok(true)
}
