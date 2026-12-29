// SPDX-License-Identifier: Apache-2.0
//! A uniform implicit-function enclosure on each seed ball using Taylor coefficients.
use crate::ct_center_sides::{cis, inverse};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use num_traits::{One, Signed, Zero};
use std::array::from_fn;

fn integer(x: i64) -> Q {
    Q::from_integer(x.into())
}

fn norm<'a>(values: impl IntoIterator<Item = &'a Q>) -> Q {
    let squared: Q = values.into_iter().map(|x| x * x).sum();
    let scale = BigInt::one() << 40u32;
    let floor = ((squared.numer() << 80u32) / squared.denom()).sqrt();
    Q::new(floor + 1, scale)
}

struct Term {
    group: usize,
    re: Q,
    im: Q,
    slope: [Q; 4],
    delta: Q,
    mask: [Q; 6],
    mask_norm: Q,
}

fn terms(
    theta: &[Q],
    frame: &[Vec<Q>],
    phases: &[Q; 36],
    tangents: &[Q; 144],
    r: &Q,
    transposed: bool,
) -> Result<Vec<Term>, String> {
    let position = |i, j| if transposed { 6 * j + i } else { 6 * i + j };
    let phase = |i: usize, j: usize| -> (Q, [Q; 4]) {
        if (1..=2).contains(&j) {
            let k = if transposed {
                2 * (j - 1) + i - 1
            } else {
                2 * (i - 1) + j - 1
            };
            return (theta[k].clone(), from_fn(|a| frame[k][a].clone()));
        }
        let (ij, i0, j0) = (position(i, j), position(i, 0), position(0, j));
        (
            &phases[ij] - &phases[i0] - &phases[j0] + &phases[0],
            from_fn(|a| {
                &tangents[4 * ij + a] - &tangents[4 * i0 + a] - &tangents[4 * j0 + a] + &tangents[a]
            }),
        )
    };
    let mut result = Vec::with_capacity(18);
    for (group, (a, b)) in [(1, 0), (0, 1), (1, -1)].into_iter().enumerate() {
        let (a, b) = (integer(a), integer(b));
        for j in 0..6 {
            let (u, du) = phase(1, j);
            let (v, dv) = phase(2, j);
            let (re, im) = cis(&(&a * u + &b * v))?;
            let slope: [Q; 4] = from_fn(|k| &a * &du[k] + &b * &dv[k]);
            let mut mask = from_fn(|_| Q::zero());
            if j >= 3 {
                mask[j - 3] = a.clone();
                mask[j] = b.clone();
            }
            let delta = r * norm(&slope);
            let mask_norm = mask.iter().map(Q::abs).sum();
            result.push(Term {
                group,
                re,
                im,
                slope,
                delta,
                mask,
                mask_norm,
            });
        }
    }
    Ok(result)
}

fn contracts(terms: &[Term], radius: &Q) -> bool {
    let mut jac = vec![vec![Q::zero(); 6]; 6];
    for t in terms {
        for (k, m) in t.mask.iter().enumerate() {
            jac[2 * t.group][k] -= &t.im * m;
            jac[2 * t.group + 1][k] += &t.re * m;
        }
    }
    let Some(matrix) = inverse(jac) else {
        return false;
    };
    let grid = Q::from_integer(BigInt::one() << 40u32);
    let eps = Q::new(BigInt::one(), BigInt::one() << 72u32);
    let tube = Q::new(1.into(), 64.into());
    for (i, raw) in matrix.iter().enumerate() {
        let row: Vec<Q> = raw.iter().map(|x| (x * &grid).round() / &grid).collect();
        let mut value = Q::zero();
        let mut err = Q::zero();
        let mut curvature = Q::zero();
        let mut gradient: [Q; 4] = from_fn(|_| Q::zero());
        let mut hessian: [Q; 16] = from_fn(|_| Q::zero());
        let mut derivative: [Q; 6] = from_fn(|k| if k == i { integer(-1) } else { Q::zero() });
        let mut mixed: [[Q; 4]; 6] = from_fn(|_| from_fn(|_| Q::zero()));
        let mut slope_error = Q::zero();
        for t in terms {
            let (x, y) = (&row[2 * t.group], &row[2 * t.group + 1]);
            let c = x * &t.re + y * &t.im;
            let first = y * &t.re - x * &t.im;
            let mag = norm([x, y]);
            let uncertainty = &eps * (x.abs() + y.abs());
            let half_delta_sq = t.delta.pow(2) / integer(2);
            value += &c;
            err += &uncertainty * (Q::one() + &t.delta + &half_delta_sq)
                + &mag * t.delta.pow(3) / integer(6);
            for (a, da) in t.slope.iter().enumerate() {
                gradient[a] += &first * da;
                for (b, db) in t.slope.iter().enumerate() {
                    hessian[4 * a + b] -= &c * da * db;
                }
            }
            for (k, m) in t.mask.iter().enumerate().filter(|(_, m)| !m.is_zero()) {
                derivative[k] += &first * m;
                for (g, da) in mixed[k].iter_mut().zip(&t.slope) {
                    *g -= &c * m * da;
                }
            }
            slope_error +=
                &t.mask_norm * (&uncertainty * (Q::one() + &t.delta) + &mag * half_delta_sq);
            curvature += mag * t.mask_norm.pow(2);
        }
        let residual = value.abs()
            + radius * norm(&gradient)
            + radius.pow(2) * norm(&hessian) / integer(2)
            + err;
        let slope = derivative.iter().map(Q::abs).sum::<Q>()
            + radius * mixed.iter().map(norm).sum::<Q>()
            + slope_error;
        if residual + (slope + curvature * &tube) * &tube >= tube {
            return false;
        }
    }
    true
}

pub fn verify(
    theta: &[Q],
    frame: &[Vec<Q>],
    phases: &[Q; 36],
    tangents: &[Q; 144],
    radius: &Q,
) -> Result<bool, String> {
    if !signature_identity() {
        return Err("side signature Laurent identity failed".into());
    }
    for transposed in [false, true] {
        let side = terms(theta, frame, phases, tangents, radius, transposed)?;
        if !contracts(&side, radius) {
            return Ok(false);
        }
    }
    Ok(true)
}

// The monomial key encodes six Laurent exponents in base 16. Each absolute
// exponent is at most six in these products, making the representation injective.
fn signature_identity() -> bool {
    use std::collections::BTreeMap;
    use std::sync::OnceLock;
    static CHECK: OnceLock<bool> = OnceLock::new();
    *CHECK.get_or_init(|| {
        const UNIT: [i64; 6] = [1, 16, 256, 4096, 65536, 1048576];
        fn determinant(used: u8, key: i64, sign: i32, out: &mut BTreeMap<i64, i32>) {
            let row = used.count_ones() as usize;
            if row == 6 {
                *out.entry(key).or_default() += sign;
                return;
            }
            for col in 0..6 {
                if used & (1 << col) != 0
                    || (row < 2 && col >= 3)
                    || ((2..4).contains(&row) && col < 3)
                {
                    continue;
                }
                let j = col % 3;
                let exponent = [UNIT[j], UNIT[j + 3], UNIT[j] - UNIT[j + 3]][row / 2];
                let swaps = (used >> (col + 1)).count_ones() + u32::from(row >= 4 && col >= 3);
                let term_sign = if swaps % 2 == 0 { sign } else { -sign };
                let shift = if row % 2 == 0 { exponent } else { -exponent };
                determinant(used | (1 << col), key + shift, term_sign, out);
            }
        }
        let mut jac = BTreeMap::new();
        determinant(0, 0, 1, &mut jac);
        let mut terms = Vec::new();
        for j in 0..3 {
            for k in 0..3 {
                if j != k {
                    let i = 3 - j - k;
                    let inversions = usize::from(i > j) + usize::from(i > k) + usize::from(j > k);
                    terms.push((
                        UNIT[j] + UNIT[k + 3],
                        if inversions % 2 == 0 { 1 } else { -1 },
                    ));
                }
            }
        }
        let mut difference: BTreeMap<i64, i32> = BTreeMap::new();
        for &(a, _) in &terms {
            for &(b, s) in &terms {
                for &(c, t) in &terms {
                    let key = a + b + c - UNIT.iter().sum::<i64>();
                    *difference.entry(-key).or_default() += s * t;
                    *difference.entry(key).or_default() -= s * t;
                }
            }
        }
        difference.retain(|_, v| *v != 0);
        jac.retain(|_, v| *v != 0);
        difference.len() == 48 && jac == difference
    })
}

/// At the original center, enclose the parent zero in the labelled child tube.
pub fn shared_anchor(parent: &[Q; 36], child: &[Q; 36], tangent: &[Q; 144], w: &[Q; 4]) -> bool {
    let difference: [Q; 36] = from_fn(|j| {
        &child[j] - &parent[j]
            + w.iter()
                .zip(&tangent[4 * j..4 * j + 4])
                .map(|(a, b)| a * b)
                .sum::<Q>()
    });
    let center_radius = Q::new(1.into(), BigInt::one() << 32u32);
    let tube = Q::new(1.into(), 64.into());
    for i in 1..=2 {
        for j in 3..6 {
            for (row, col) in [(i, j), (j, i)] {
                let delta = &difference[6 * row + col] - &difference[6 * row] - &difference[col]
                    + &difference[0];
                if delta.abs() + &center_radius >= tube {
                    return false;
                }
            }
        }
    }
    true
}
