//! DER-12308. Operational inner-slot splitting without complex multiplication, five-way
//! equivalence of non-complex record terms, upstream non-derivation (`OWE-10300`, `OWE-14`,
//! `OWE-15`), and phase-coupled mixing orientation check.
//!
//! Lean module mirrored: `WitnessedDifference.OperationalInnerSplitting`
//! (`fm/lean/Math/WitnessedDifference/OperationalInnerSplitting.lean`):
//! `inner_disjoint_additive_iff_split`, `der11040_full_incompatible_with_outer_mixing`,
//! `par1_unit_split_polar_identity`, `rat_archimedean_linear_escape`,
//! `qForm_probeIndep_iff_bilin_zero`, `qForm_reciprocal`, `five_way_operational_equivalence`,
//! `qStar_upstream_countermodel`, `inner_disjoint_and_inner_swap_selects_isotropic`,
//! `inner_swap_alone_allows_nonsquare`, `phase_mix_selects_isotropic`,
//! `phase_mix_distinguishes_orientation`.
//!
//! Exact integer and `Ratio<i128>` rational arithmetic only (zero floating point).

use num_bigint::BigInt;
use num_rational::{BigRational, Ratio};
use num_traits::{CheckedMul, Signed};

use crate::spine::information::gaussian_readout::{q_from_big, q_to_big};
use crate::spine::information::inner_bookkeeping::{
    d_op, j_op, k_op, Pair, Q, q_form, q_form_big,
};

pub type State2 = (Pair, Pair);

const OUT_OF_RANGE: &str =
    "operational_inner_splitting: exact value out of the i64/i128 range (no verdict)";

fn ck<T>(x: Option<T>) -> T {
    x.expect(OUT_OF_RANGE)
}

/// Componentwise addition on `Z^2`.
pub fn add_pair(u: Pair, v: Pair) -> Pair {
    (ck(u.0.checked_add(v.0)), ck(u.1.checked_add(v.1)))
}

/// Componentwise subtraction on `Z^2`.
pub fn sub_pair(u: Pair, v: Pair) -> Pair {
    (ck(u.0.checked_sub(v.0)), ck(u.1.checked_sub(v.1)))
}

/// Integer scalar multiplication on `Z^2`.
pub fn smul_pair(r: i64, u: Pair) -> Pair {
    (ck(r.checked_mul(u.0)), ck(r.checked_mul(u.1)))
}

/// Slot-disjoint predicate (`DER-11040` support disjointness on `Z^2`).
pub fn slot_disjoint(x: Pair, y: Pair) -> bool {
    (x.0 == 0 || y.0 == 0) && (x.1 == 0 || y.1 == 0)
}

/// `TwoMoves` polarized pairing `polar_q(u, v) = q(u + v) - q(u - v)` for `qForm A B C`.
pub fn polar_pair_qform(a: Q, b: Q, c: Q, u: Pair, v: Pair) -> Q {
    let diff = q_form_big(a, b, c, add_pair(u, v)) - q_form_big(a, b, c, sub_pair(u, v));
    q_from_big(diff, OUT_OF_RANGE)
}

/// Symmetric bilinear form `A u1 v1 + B (u1 v2 + u2 v1) + C u2 v2`.
pub fn q_bilin(a: Q, b: Q, c: Q, u: Pair, v: Pair) -> Q {
    let (ba, bb, bc) = (q_to_big(a), q_to_big(b), q_to_big(c));
    let u1 = BigRational::from_integer(BigInt::from(u.0));
    let u2 = BigRational::from_integer(BigInt::from(u.1));
    let v1 = BigRational::from_integer(BigInt::from(v.0));
    let v2 = BigRational::from_integer(BigInt::from(v.1));
    let val = ba * &u1 * &v1 + bb * (&u1 * &v2 + &u2 * &v1) + bc * &u2 * &v2;
    q_from_big(val, OUT_OF_RANGE)
}

/// Constructive Archimedean escape witness `(p, r)` with `r > 0` and `p in {-1, 1}`
/// such that `2 r p beta + p^2 gamma < 0` whenever `beta != 0` and `r` fits in `i64`.
pub fn archimedean_escape_witness(beta: Q, gamma: Q) -> Option<(i64, i64)> {
    let zero = Ratio::from_integer(0);
    if beta == zero {
        return None;
    }
    let bd = u128::try_from(*beta.denom()).ok()?;
    let gn_plus_1 = gamma.numer().unsigned_abs().checked_add(1)?;
    let r_u128 = gn_plus_1.checked_mul(bd)?;
    let r = i64::try_from(r_u128).ok()?;
    let p = if beta.is_positive() { -1 } else { 1 };
    Some((p, r))
}

/// Bounded check of `ProbeIndep` on `p in -bound..=bound`, `r in 1..=bound`.
pub fn probe_indep_on_box(a: Q, b: Q, c: Q, u: Pair, v: Pair, bound: i64) -> bool {
    if bound < 1 {
        return true;
    }
    let neg_bound = -bound;
    const FAST_COEFF: u128 = 1_000_000;
    let small_q = |q: Q| -> bool {
        *q.denom() > 0
            && (*q.denom() as u128) <= FAST_COEFF
            && q.numer().unsigned_abs() <= FAST_COEFF
    };
    if small_q(a)
        && small_q(b)
        && small_q(c)
        && u.0.unsigned_abs() <= 500
        && u.1.unsigned_abs() <= 500
        && v.0.unsigned_abs() <= 500
        && v.1.unsigned_abs() <= 500
        && bound <= 1_000
    {
        let qu = q_form(a, b, c, u);
        for r in 1..=bound {
            let rr = Ratio::from_integer((r as i128) * (r as i128));
            let lhs = ck(rr.checked_mul(&qu));
            for p in neg_bound..=bound {
                let comb = add_pair(smul_pair(r, u), smul_pair(p, v));
                if lhs > q_form(a, b, c, comb) {
                    return false;
                }
            }
        }
        return true;
    }
    let qu_big = q_form_big(a, b, c, u);
    for r in 1..=bound {
        let r_big = BigInt::from(r);
        let lhs = BigRational::from_integer(&r_big * &r_big) * &qu_big;
        for p in neg_bound..=bound {
            let comb = add_pair(smul_pair(r, u), smul_pair(p, v));
            if lhs > q_form_big(a, b, c, comb) {
                return false;
            }
        }
    }
    true
}

/// Check `SlotSignFlip` (`q(D z) == q(z)`) across `[-bound, bound]^2`.
pub fn slot_sign_flip_on_box(a: Q, b: Q, c: Q, bound: i64) -> bool {
    if bound < 0 {
        return true;
    }
    let neg_bound = -bound;
    for x in neg_bound..=bound {
        for y in neg_bound..=bound {
            let z = (x, y);
            if q_form_big(a, b, c, d_op(z)) != q_form_big(a, b, c, z) {
                return false;
            }
        }
    }
    true
}

/// Check `InnerSwap` (`q(K z) == q(z)`) across `[-bound, bound]^2`.
pub fn inner_swap_on_box(a: Q, b: Q, c: Q, bound: i64) -> bool {
    if bound < 0 {
        return true;
    }
    let neg_bound = -bound;
    for x in neg_bound..=bound {
        for y in neg_bound..=bound {
            let z = (x, y);
            if q_form_big(a, b, c, k_op(z)) != q_form_big(a, b, c, z) {
                return false;
            }
        }
    }
    true
}

/// Real two-sector Hadamard mixing `m(a, b) = (a + b, a - b)`.
pub fn mix_real(s: State2) -> State2 {
    (add_pair(s.0, s.1), sub_pair(s.0, s.1))
}

/// Positive-orientation phase-coupled two-sector mixing `M_J(a, b) = (a + J b, a - J b)`.
pub fn mix_phase_pos(s: State2) -> State2 {
    let jb = j_op(s.1);
    (add_pair(s.0, jb), sub_pair(s.0, jb))
}

/// Negative-orientation phase-coupled two-sector mixing `M_{-J}(a, b) = (a - J b, a + J b)`.
pub fn mix_phase_neg(s: State2) -> State2 {
    let jb = j_op(s.1);
    (sub_pair(s.0, jb), add_pair(s.0, jb))
}

/// Squared Euclidean / Gaussian modulus `m^2 + n^2` on `Z^2`.
pub fn norm_sq_pair(z: Pair) -> i64 {
    let sum = (z.0 as i128)
        .checked_mul(z.0 as i128)
        .and_then(|x| x.checked_add((z.1 as i128).checked_mul(z.1 as i128)?));
    ck(sum.and_then(|v| i64::try_from(v).ok()))
}
