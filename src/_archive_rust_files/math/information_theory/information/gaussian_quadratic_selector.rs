//! Separable and non-separable weight-keeping readouts on `Z[i]` (`DER-12310`, `DER-12311`, `DER-12312`).
//!
//! Mirrors `fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean`:
//! - Sylvester Hadamard `H_{2^k}` (`k >= 1`) forces `c = 2^k` and common PSD quadratic forms
//!   `q(m, n) = A m^2 + 2 B m n + C n^2` across all sectors;
//! - quarter-turn invariance `q(i z) = q(z)` selects `A (m^2 + n^2)`, and no finite pair list
//!   forces quarter-turn invariance;
//! - cyclic `C_4` DFT mixing forces `c = 4` and `A (m^2 + n^2)` without an extra quarter-turn term;
//! - non-separable `H_2` readouts peel uniquely into `(depth, seed)` outside `Im(H_2)`, realizing
//!   every rational multiplier `c >= 0`.
//! Exact integer and `BigRational` arithmetic only; zero floating point.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};

/// Gaussian integer `(re, im)` in `Z[i]`.
pub type Gi = (i128, i128);

pub fn gi_add(a: Gi, b: Gi) -> Gi {
    (
        a.0.checked_add(b.0).expect("gi_add real overflow"),
        a.1.checked_add(b.1).expect("gi_add imag overflow"),
    )
}

pub fn gi_sub(a: Gi, b: Gi) -> Gi {
    (
        a.0.checked_sub(b.0).expect("gi_sub real overflow"),
        a.1.checked_sub(b.1).expect("gi_sub imag overflow"),
    )
}

pub fn gi_neg(a: Gi) -> Gi {
    (
        a.0.checked_neg().expect("gi_neg real overflow"),
        a.1.checked_neg().expect("gi_neg imag overflow"),
    )
}

/// Quarter-turn `i * (m, n) = (-n, m)`.
pub fn gi_turn(z: Gi) -> Gi {
    (z.1.checked_neg().expect("gi_turn overflow"), z.0)
}

pub fn gi_energy(z: Gi) -> i128 {
    z.0.checked_mul(z.0)
        .and_then(|r2| z.1.checked_mul(z.1).and_then(|i2| r2.checked_add(i2)))
        .expect("gi_energy overflow")
}

pub fn rat_i128(n: i128) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

pub fn rat_frac(num: i128, den: i128) -> BigRational {
    BigRational::new(BigInt::from(num), BigInt::from(den))
}

/// Evaluates `A m^2 + 2 B m n + C n^2` at `z = (m, n)`.
pub fn eval_q(a: &BigRational, b: &BigRational, c: &BigRational, z: Gi) -> BigRational {
    let m = rat_i128(z.0);
    let n = rat_i128(z.1);
    let two = rat_i128(2);
    a * &m * &m + &two * b * &m * &n + c * &n * &n
}

/// Exact PSD condition `A >= 0, C >= 0, A C - B^2 >= 0` over `Q`.
pub fn is_psd(a: &BigRational, b: &BigRational, c: &BigRational) -> bool {
    !a.is_negative() && !c.is_negative() && !(a * c - b * b).is_negative()
}

/// Exact check of quarter-turn invariance `A == C && B == 0`.
pub fn is_quarter_turn_invariant(a: &BigRational, b: &BigRational, c: &BigRational) -> bool {
    a == c && b.is_zero()
}

/// Recursive Sylvester Hadamard transform `H_{2^k}` on `2^k` Gaussian integers.
pub fn sylvester_mix(k: usize, x: &[Gi]) -> Vec<Gi> {
    let len = u32::try_from(k)
        .ok()
        .and_then(|sh| 1usize.checked_shl(sh))
        .expect("sylvester_mix 2^k overflow");
    assert_eq!(x.len(), len);
    if k == 0 {
        return x.to_vec();
    }
    let half = len / 2;
    let u = sylvester_mix(k - 1, &x[..half]);
    let v = sylvester_mix(k - 1, &x[half..]);
    let mut out = Vec::with_capacity(len);
    for i in 0..half {
        out.push(gi_add(u[i], v[i]));
    }
    for i in 0..half {
        out.push(gi_sub(u[i], v[i]));
    }
    out
}

/// Checks `sum_i q(H_{2^k}(x)_i) == c * sum_i q(x_i)`.
pub fn keeps_sylvester_weight<F>(k: usize, q: F, c: &BigRational, x: &[Gi]) -> bool
where
    F: Fn(Gi) -> BigRational,
{
    let hx = sylvester_mix(k, x);
    let lhs: BigRational = hx.into_iter().map(&q).sum();
    let rhs_sum: BigRational = x.iter().copied().map(&q).sum();
    lhs == c * rhs_sum
}

/// Given any finite list of input pairs `(a, b)`, returns `b_scale = max(2, max_{pairs}(2(|a|^2+|b|^2)+1))`
/// for the anisotropic PSD form `(A, B_param, C) = (B^2, B, B^2)` (`B^2 m^2 + 2 B m n + B^2 n^2`).
pub fn finite_test_adversary_params(pairs: &[(Gi, Gi)]) -> (BigRational, BigRational, BigRational) {
    let mut b_bound = BigInt::from(2);
    let energy_bi = |z: Gi| -> BigInt {
        let r = BigInt::from(z.0);
        let im = BigInt::from(z.1);
        &r * &r + &im * &im
    };
    for &(a, b) in pairs {
        let cur = BigInt::from(2) * (energy_bi(a) + energy_bi(b)) + BigInt::from(1);
        if cur > b_bound {
            b_bound = cur;
        }
    }
    let b_rat = BigRational::from_integer(b_bound);
    let b_sq = &b_rat * &b_rat;
    (b_sq.clone(), b_rat, b_sq)
}

/// Four-sector cyclic DFT `C_4` on `Z[i]^4`:
/// `(x0 + x1 + x2 + x3, x0 + i x1 - x2 - i x3, x0 - x1 + x2 - x3, x0 - i x1 - x2 + i x3)`.
pub fn c4_mix(x: [Gi; 4]) -> [Gi; 4] {
    let [x0, x1, x2, x3] = x;
    let ix1 = gi_turn(x1);
    let ix3 = gi_turn(x3);
    [
        gi_add(gi_add(x0, x1), gi_add(x2, x3)),
        gi_add(gi_sub(x0, x2), gi_sub(ix1, ix3)),
        gi_sub(gi_add(x0, x2), gi_add(x1, x3)),
        gi_sub(gi_sub(x0, x2), gi_sub(ix1, ix3)),
    ]
}

/// Checks whether `y = (p, r)` lies in `Im(H_2)` (`p + r` has even coordinates).
pub fn in_h2_image(y: (Gi, Gi)) -> bool {
    (y.0 .0 & 1) == (y.1 .0 & 1) && (y.0 .1 & 1) == (y.1 .1 & 1)
}

pub fn h2_mix(x: (Gi, Gi)) -> (Gi, Gi) {
    (gi_add(x.0, x.1), gi_sub(x.0, x.1))
}

pub fn h2_parent(y: (Gi, Gi)) -> (Gi, Gi) {
    let mid_re = i128::try_from((BigInt::from(y.0 .0) + BigInt::from(y.1 .0)) / 2)
        .expect("midpoint fits in i128");
    let mid_im = i128::try_from((BigInt::from(y.0 .1) + BigInt::from(y.1 .1)) / 2)
        .expect("midpoint fits in i128");
    let a = (mid_re, mid_im);
    (a, gi_sub(y.0, a))
}

/// Peels a pair `y` in `Z[i] × Z[i]` uniquely into `(depth, seed)` where `y = H_2^depth(seed)`
/// and `seed` lies outside `Im(H_2)` (or `(0, ((0,0),(0,0)))` when `y == 0`).
pub fn orbit_decomp(mut y: (Gi, Gi)) -> (usize, (Gi, Gi)) {
    if y == ((0, 0), (0, 0)) {
        return (0, y);
    }
    let mut depth = 0usize;
    while in_h2_image(y) {
        y = h2_parent(y);
        depth += 1;
    }
    (depth, y)
}

/// Evaluates `seed_readout(c, f, x) = c^depth * f(seed)` (`0` at origin).
pub fn seed_readout<F>(c: &BigRational, f: F, x: (Gi, Gi)) -> BigRational
where
    F: Fn((Gi, Gi)) -> BigRational,
{
    if x == ((0, 0), (0, 0)) {
        return BigRational::zero();
    }
    let (depth, seed) = orbit_decomp(x);
    let mut pow_c = rat_i128(1);
    for _ in 0..depth {
        pow_c *= c;
    }
    pow_c * f(seed)
}

/// Positive quadratic non-separable witness `3 x^2 + 2 x y + y^2` (`x = Re a, y = Re b`) at `c = 2`.
pub fn quad_non_sep(p: (Gi, Gi)) -> BigRational {
    let x = BigInt::from(p.0 .0);
    let y = BigInt::from(p.1 .0);
    BigRational::from_integer(BigInt::from(3) * &x * &x + BigInt::from(2) * &x * &y + &y * &y)
}

/// Symmetric non-separable witness at `c = 2`: `x^2 + y^2` when `Im a == 0 && Im b == 0`, else `0`.
pub fn sym_non_sep(p: (Gi, Gi)) -> BigRational {
    if p.0 .1 == 0 && p.1 .1 == 0 {
        let x = BigInt::from(p.0 .0);
        let y = BigInt::from(p.1 .0);
        BigRational::from_integer(&x * &x + &y * &y)
    } else {
        BigRational::zero()
    }
}
