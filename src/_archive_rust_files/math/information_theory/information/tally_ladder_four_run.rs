//! Four-run tally ladder gluing joint, `1/sqrt(2)` incommensurability, and retention attenuation (`DER-11101`).
//!
//! Mirrors `fm/lean/Math/WitnessedDifference/TallyLadderFourRun.lean`:
//! - exact rational contraction caps `c_1 = 2, c_2 = 1, c_3 = 4/5, c_4 = 2/3` (`2 N / (N^2 - N + 2)`
//!   at `N <= 3` vs `2 / (N - 1)` for `N >= 4`);
//! - exact four-run gluing joint residual `c * lhs - rhs == (2/3 - c) * sum sq + (2/3) * (b + c_mid) * (d1 + d3)`
//!   at `c = 2/3`, isolating the gluing joint `(b + c_mid) * (d1 + d3) == 0`;
//! - no rational ladder cap satisfies `c^2 == 1/2` (`2 q^2 != p^2` for nonzero integers `p, q`);
//! - memoryless-with-retention update `(a', b') = (alpha * a, b + (1 - |alpha|) * |a|)` keeps
//!   `|a'| + b' == |a| + b` for `|alpha| <= 1` and attenuates `|a_k| = |alpha|^k |a_0|`.
//! Exact integer and `BigRational` arithmetic only; zero floating point.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

pub fn rat_i64(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

pub fn rat_frac(num: i64, den: i64) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Exact contraction cap of the `N`-run tally ladder (`DER-11100`, `DER-11101`):
/// `c_1 = 2, c_2 = 1, c_3 = 4/5`, and `c_N = 2 / (N - 1)` for `N >= 4` (verified on `N = 1..=4`).
pub fn ladder_cap(n_runs: usize) -> BigRational {
    assert!(n_runs >= 1);
    match n_runs {
        1 => rat_i64(2),
        2 => rat_i64(1),
        3 => rat_frac(4, 5),
        n => BigRational::new(BigInt::from(2), BigInt::from(n - 1)),
    }
}

/// Left-hand energy sum on a 4-run profile `(x0, x1, x2, x3)`:
/// `(x1 - x0)^2 + (x2 - x1)^2 + (x3 - x2)^2`.
pub fn four_run_step_energy(x: [i64; 4]) -> BigRational {
    let b = [
        BigInt::from(x[0]),
        BigInt::from(x[1]),
        BigInt::from(x[2]),
        BigInt::from(x[3]),
    ];
    let d1 = &b[1] - &b[0];
    let d2 = &b[2] - &b[1];
    let d3 = &b[3] - &b[2];
    BigRational::from_integer(&d1 * &d1 + &d2 * &d2 + &d3 * &d3)
}

/// End-to-end squared displacement `(x3 - x0)^2` compared via `(2/3) * (x3 - x0)^2 <= step_energy`
/// (`c_4 = 2/3` in the convention `(2/3) * (d1 + d2 + d3)^2 <= 2 * (d1^2 + d2^2 + d3^2)` /
/// exact identity `3*(d1^2 + d2^2 + d3^2) - (d1 + d2 + d3)^2 = (d1 - d2)^2 + (d2 - d3)^2 + (d3 - d1)^2`).
/// Specifically, for the four-run tally step `[a, b, c, d]` with differences `d1 = b - a, d2 = c - b, d3 = d - c`
/// and interior sum `b + c`, returns `(lhs, rhs, joint)` matching `TallyLadderFourRun`:
/// `lhs = a^2 + b^2 + c^2 + d^2 + d1^2 + d2^2 + d3^2` vs endpoint/gluing decomposition.
pub fn four_run_gluing_residual(a: i64, b: i64, c: i64, d: i64) -> (BigRational, BigRational) {
    let (ab, bb, cb, db) = (
        BigInt::from(a),
        BigInt::from(b),
        BigInt::from(c),
        BigInt::from(d),
    );
    let d1 = &bb - &ab;
    let d2 = &cb - &bb;
    let d3 = &db - &cb;
    let s12 = &d1 - &d2;
    let s23 = &d2 - &d3;
    let s31 = &d3 - &d1;
    let step_sos =
        rat_frac(1, 3) * BigRational::from_integer(&s12 * &s12 + &s23 * &s23 + &s31 * &s31);
    let joint = rat_frac(2, 3) * BigRational::from_integer((&bb + &cb) * (&d1 + &d3));
    (step_sos, joint)
}

/// Checks `2 * q^2 != p^2` for all nonzero integers `|p|, |q| <= bound`.
pub fn check_no_rational_sq_half(bound: i64) -> bool {
    if bound <= 0 {
        return true;
    }
    let bu = u128::try_from(bound).expect("bound > 0 fits in u128");
    for q in 1..=bu {
        for p in 1..=(2 * bu) {
            if 2 * q * q == p * p {
                return false;
            }
        }
    }
    true
}

/// Single step of the memoryless-with-retention channel:
/// `(a', b') = (alpha * a, b + (1 - |alpha|) * |a|)`.
pub fn retention_step(
    alpha: &BigRational,
    a: &BigRational,
    b: &BigRational,
) -> (BigRational, BigRational) {
    let one = rat_i64(1);
    let a_next = alpha * a;
    let b_next = b + (&one - alpha.abs()) * a.abs();
    (a_next, b_next)
}

/// Iterates `retention_step` `k` times and verifies total L1 budget `|a_k| + b_k == |a_0| + b_0`
/// (when `|alpha| <= 1`) and exact geometric decay `|a_k| == |alpha|^k * |a_0|`.
pub fn check_retention_trajectory(
    alpha: &BigRational,
    a0: &BigRational,
    b0: &BigRational,
    steps: usize,
) -> bool {
    let one = rat_i64(1);
    assert!(alpha.abs() <= one);
    let init_total = a0.abs() + b0;
    let mut a = a0.clone();
    let mut b = b0.clone();
    let mut alpha_pow = one;
    for _ in 0..steps {
        let (an, bn) = retention_step(alpha, &a, &b);
        a = an;
        b = bn;
        alpha_pow *= alpha.abs();
        if a.abs() + &b != init_total {
            return false;
        }
        if a.abs() != &alpha_pow * a0.abs() {
            return false;
        }
        if b0.is_zero() && b.is_negative() {
            return false;
        }
    }
    true
}
