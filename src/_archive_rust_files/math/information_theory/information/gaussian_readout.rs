//! DER-12306. Gaussian-integer pair readouts under mixing, swap, parallelogram, and axis separability.
//!
//! Lean module mirrored: `WitnessedDifference.GaussianReadout`
//! (`fm/lean/Math/WitnessedDifference/GaussianReadout.lean`): `m`, `unmix`, `isRoot`, `decomp`, `vTwo`,
//! `depth_sum`, `root_class_sizes`, `orbit_class`, `par_readout`, `rational_squares`,
//! `mix_swap_par`, `mix_add`, `testComponent_depth_le_l1Bound`, `testComponentBool_iff`,
//! `weak_axis_re_im_counterexample`, `weak_real_axes_counterexample`.
//!
//! Exact integer and `Ratio<i128>` rational arithmetic only (zero floating point).
//! Finite checks on bounded boxes mirror the Lean definitions on finite state sets.

use num_bigint::BigInt;
use num_rational::{BigRational, Ratio};
use num_traits::Zero;

pub type Q = Ratio<i128>;
pub type Gi = (i64, i64);
pub type State = (Gi, Gi);

pub const ZERO_GI: Gi = (0, 0);
pub const ZERO_STATE: State = (ZERO_GI, ZERO_GI);
pub const TEST_PAIR: State = ((1, 0), (0, 1));

const OUT_OF_RANGE: &str =
    "gaussian_readout: exact value out of the i64/i128/usize range (no verdict)";

fn ck<T>(x: Option<T>) -> T {
    x.expect(OUT_OF_RANGE)
}

pub(crate) fn q_to_big(q: Q) -> BigRational {
    BigRational::new(BigInt::from(*q.numer()), BigInt::from(*q.denom()))
}

pub(crate) fn q_from_big(r: BigRational, msg: &str) -> Q {
    let n = i128::try_from(r.numer()).expect(msg);
    let d = i128::try_from(r.denom()).expect(msg);
    Ratio::new_raw(n, d)
}

pub fn gi_add(a: Gi, b: Gi) -> Gi {
    (ck(a.0.checked_add(b.0)), ck(a.1.checked_add(b.1)))
}

pub fn gi_sub(a: Gi, b: Gi) -> Gi {
    (ck(a.0.checked_sub(b.0)), ck(a.1.checked_sub(b.1)))
}

pub fn gi_neg(a: Gi) -> Gi {
    (ck(a.0.checked_neg()), ck(a.1.checked_neg()))
}

pub fn state_add(s: State, t: State) -> State {
    (gi_add(s.0, t.0), gi_add(s.1, t.1))
}

pub fn state_sub(s: State, t: State) -> State {
    (gi_sub(s.0, t.0), gi_sub(s.1, t.1))
}

/// Mixing map `M(a, b) = (a + b, a - b)` on `Z[i]^2`.
pub fn mix(s: State) -> State {
    (gi_add(s.0, s.1), gi_sub(s.0, s.1))
}

/// Coordinate swap `(a, b) -> (b, a)` on `Z[i]^2`.
pub fn swap(s: State) -> State {
    (s.1, s.0)
}

/// Iterated mixing `M^n(s)`.
pub fn iter_mix(mut n: usize, mut s: State) -> State {
    while n > 0 {
        s = mix(s);
        n -= 1;
    }
    s
}

/// Congruence modulo `2 Z[i]`: `a.re === b.re (mod 2)` and `a.im === b.im (mod 2)`.
pub fn eq_mod2(a: Gi, b: Gi) -> bool {
    (a.0 & 1) == (b.0 & 1) && (a.1 & 1) == (b.1 & 1)
}

/// Partial inverse `unmix(u, v) = ((u + v) / 2, (u - v) / 2)` when `u === v (mod 2)`.
pub fn unmix(s: State) -> Option<State> {
    if !eq_mod2(s.0, s.1) {
        return None;
    }
    let (a0, a1) = (s.0 .0 as i128, s.0 .1 as i128);
    let (b0, b1) = (s.1 .0 as i128, s.1 .1 as i128);
    Some((
        (((a0 + b0) / 2) as i64, ((a1 + b1) / 2) as i64),
        (((a0 - b0) / 2) as i64, ((a1 - b1) / 2) as i64),
    ))
}

/// Root predicate `s != (0, 0)` and `a !== b (mod 2 Z[i])`.
pub fn is_root(s: State) -> bool {
    s != ZERO_STATE && !eq_mod2(s.0, s.1)
}

/// Ray decomposition `s = M^n(p)` with `is_root(p)` for `s != (0, 0)`.
pub fn ray_decomp(mut s: State) -> Option<(usize, State)> {
    if s == ZERO_STATE {
        return None;
    }
    let mut n = 0usize;
    while let Some(prev) = unmix(s) {
        s = prev;
        n += 1;
    }
    Some((n, s))
}

/// Exact 2-adic valuation `v_2(s)` on `Z[i]^2 \ {(0, 0)}`: largest `d` with `2^d | s`.
pub fn v_two(mut s: State) -> Option<usize> {
    if s == ZERO_STATE {
        return None;
    }
    let mut d = 0usize;
    while eq_mod2(s.0, ZERO_GI) && eq_mod2(s.1, ZERO_GI) {
        s = ((s.0 .0 / 2, s.0 .1 / 2), (s.1 .0 / 2, s.1 .1 / 2));
        d += 1;
    }
    Some(d)
}

/// Distinct `D_4` signed-permutation images `{ (eps1 a, eps2 b), (eps1 b, eps2 a) }`.
pub fn signed_perm_orbit(s: State) -> Vec<State> {
    let signs = [1i64, -1i64];
    let scale = |e: i64, z: Gi| -> Gi { (ck(e.checked_mul(z.0)), ck(e.checked_mul(z.1))) };
    let mut out = Vec::new();
    for &e1 in &signs {
        for &e2 in &signs {
            let p1 = (scale(e1, s.0), scale(e2, s.1));
            if !out.contains(&p1) {
                out.push(p1);
            }
            let p2 = (scale(e1, s.1), scale(e2, s.0));
            if !out.contains(&p2) {
                out.push(p2);
            }
        }
    }
    out
}

fn l1_bound_u128(s: State) -> u128 {
    (s.0 .0.unsigned_abs() as u128)
        + (s.0 .1.unsigned_abs() as u128)
        + (s.1 .0.unsigned_abs() as u128)
        + (s.1 .1.unsigned_abs() as u128)
}

/// `L1` coordinate bound `|a_1| + |a_2| + |b_1| + |b_2|`.
pub fn l1_bound(s: State) -> usize {
    ck(usize::try_from(l1_bound_u128(s)).ok())
}

/// Computable bounded search for membership in `testComponent` (`n <= l1_bound(s)`),
/// mirroring Lean `testComponentBool` without overflowing on large `State` coordinates.
pub fn test_component_bool(s: State) -> bool {
    let roots = signed_perm_orbit(TEST_PAIR);
    // On Z[i]^2, M^n(p) for p in signed_perm_orbit(TEST_PAIR) leaves i64 range for all n >= 127.
    let max_depth = l1_bound_u128(s).min(126) as usize;
    let target = (
        (s.0 .0 as i128, s.0 .1 as i128),
        (s.1 .0 as i128, s.1 .1 as i128),
    );
    for &p in &roots {
        let mut cur = (
            (p.0 .0 as i128, p.0 .1 as i128),
            (p.1 .0 as i128, p.1 .1 as i128),
        );
        if cur == target {
            return true;
        }
        for _ in 0..max_depth {
            cur = (
                (cur.0 .0 + cur.1 .0, cur.0 .1 + cur.1 .1),
                (cur.0 .0 - cur.1 .0, cur.0 .1 - cur.1 .1),
            );
            if cur == target {
                return true;
            }
        }
    }
    false
}

/// Squared Gaussian norm `|a|^2 + |b|^2` as `Q`.
pub fn norm4_q(s: State) -> Q {
    let sq = |x: i64| -> u128 {
        let u = x.unsigned_abs() as u128;
        u * u
    };
    let sum = sq(s.0 .0)
        .checked_add(sq(s.0 .1))
        .and_then(|acc| acc.checked_add(sq(s.1 .0)))
        .and_then(|acc| acc.checked_add(sq(s.1 .1)))
        .and_then(|acc| i128::try_from(acc).ok());
    Ratio::from_integer(ck(sum))
}

/// Counterexample `exReIm` (`cutNorm`): `|a|^2 + |b|^2` outside `testComponent`, `0` on `testComponent`.
pub fn ex_re_im(s: State) -> Q {
    if test_component_bool(s) {
        Q::zero()
    } else {
        norm4_q(s)
    }
}

/// Counterexample `exReal`: `|a|^2 + |b|^2` when `Im(a) = Im(b) = 0`, `0` otherwise.
pub fn ex_real_axes(s: State) -> Q {
    if s.0 .1 == 0 && s.1 .1 == 0 {
        norm4_q(s)
    } else {
        Q::zero()
    }
}

/// Separable binary quadratic readout `axisSum(d, e, f)(a, b) = q(a) + q(b)`.
pub fn axis_sum(d: Q, e: Q, f: Q, s: State) -> Q {
    let bd = q_to_big(d);
    let be = q_to_big(e);
    let bf = q_to_big(f);
    let two = BigRational::from_integer(BigInt::from(2));
    let bin_q = |z: Gi| -> BigRational {
        let x = BigRational::from_integer(BigInt::from(z.0));
        let y = BigRational::from_integer(BigInt::from(z.1));
        &bd * &x * &x + &two * &be * &x * &y + &bf * &y * &y
    };
    q_from_big(bin_q(s.0) + bin_q(s.1), OUT_OF_RANGE)
}

/// Polarized symmetric `4 x 4` rational matrix `B(e_i, e_j) = (R(e_i + e_j) - R(e_i - e_j)) / 4`.
pub fn polarize_mat4<F: Fn(State) -> Q>(r: &F) -> [[Q; 4]; 4] {
    let basis: [State; 4] = [
        ((1, 0), (0, 0)),
        ((0, 1), (0, 0)),
        ((0, 0), (1, 0)),
        ((0, 0), (0, 1)),
    ];
    let four = BigRational::from_integer(BigInt::from(4));
    let mut a = [[Q::zero(); 4]; 4];
    for i in 0..4 {
        for j in 0..4 {
            let plus = q_to_big(r(state_add(basis[i], basis[j])));
            let minus = q_to_big(r(state_sub(basis[i], basis[j])));
            a[i][j] = q_from_big((plus - minus) / &four, OUT_OF_RANGE);
        }
    }
    a
}

/// Evaluate `v^T A v` on a 4-slot state `s`.
pub fn eval_mat4(a: &[[Q; 4]; 4], s: State) -> Q {
    let v = [
        BigRational::from_integer(BigInt::from(s.0 .0)),
        BigRational::from_integer(BigInt::from(s.0 .1)),
        BigRational::from_integer(BigInt::from(s.1 .0)),
        BigRational::from_integer(BigInt::from(s.1 .1)),
    ];
    let mut sum = BigRational::zero();
    for i in 0..4 {
        for j in 0..4 {
            sum += &v[i] * q_to_big(a[i][j]) * &v[j];
        }
    }
    q_from_big(sum, OUT_OF_RANGE)
}

/// Constructive 4-step rational Lagrange square peeling `A = sum_{k=0}^3 d_k (b_k . v)^2`
/// mirroring `peelMat` and `rational_squares`.
pub fn lagrange_peel4(a: [[Q; 4]; 4]) -> ([Q; 4], [[Q; 4]; 4]) {
    let mut cur: [[BigRational; 4]; 4] =
        std::array::from_fn(|i| std::array::from_fn(|j| q_to_big(a[i][j])));
    let mut d: [BigRational; 4] = std::array::from_fn(|_| BigRational::zero());
    let mut b: [[BigRational; 4]; 4] =
        std::array::from_fn(|_| std::array::from_fn(|_| BigRational::zero()));
    for k in 0..4 {
        let diag = cur[k][k].clone();
        d[k] = diag.clone();
        if !diag.is_zero() {
            for j in 0..4 {
                b[k][j] = &cur[k][j] / &diag;
            }
            let row = b[k].clone();
            for i in 0..4 {
                for j in 0..4 {
                    cur[i][j] -= &diag * &row[i] * &row[j];
                }
            }
        }
    }
    let d_out = std::array::from_fn(|i| q_from_big(d[i].clone(), OUT_OF_RANGE));
    let b_out = std::array::from_fn(|i| {
        std::array::from_fn(|j| q_from_big(b[i][j].clone(), OUT_OF_RANGE))
    });
    (d_out, b_out)
}

/// Enumerate all states in `Z[i]^2` with coordinates in `-bound..=bound`.
pub fn state_box(bound: i64) -> Vec<State> {
    if bound < 0 {
        return Vec::new();
    }
    let neg = -bound;
    let mut out = Vec::new();
    for a1 in neg..=bound {
        for a2 in neg..=bound {
            for b1 in neg..=bound {
                for b2 in neg..=bound {
                    out.push(((a1, a2), (b1, b2)));
                }
            }
        }
    }
    out
}
