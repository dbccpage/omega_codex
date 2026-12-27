//! Prime-indexed zero-weight frame residuals and the other non-quadratic ray functions of the
//! finite model.
//!
//! AuthorityEffect: None. Each function mirrors the Lean definition named in its comment
//! (`fm/lean/Math/QuantumInfo/BornGaussianFiniteModel.lean`).

use crate::exact::{q0, q1, qi, qmin, Q};
use crate::gauss::{GVec, GaussRat};
use crate::{fail, Check};
use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{One, Signed, Zero};

/// The p-adic valuation of a positive integer; 0 for `n <= 0` or `p < 2`.
pub fn vp_nat(p: i64, n: &BigInt) -> i64 {
    if !n.is_positive() || p < 2 {
        return 0;
    }
    let pb = BigInt::from(p);
    let mut n = n.clone();
    let mut v = 0;
    while (&n % &pb).is_zero() {
        n /= &pb;
        v += 1;
    }
    v
}

/// The p-free part of a positive integer; 0 for `n <= 0` or `p < 2`.
pub fn pp_part_nat(p: i64, n: &BigInt) -> BigInt {
    if !n.is_positive() || p < 2 {
        return BigInt::zero();
    }
    let pb = BigInt::from(p);
    let mut n = n.clone();
    while (&n % &pb).is_zero() {
        n /= &pb;
    }
    n
}

/// The p-adic valuation of a positive rational; 0 for `x <= 0`.
pub fn vp_rat(p: i64, x: &Q) -> i64 {
    if !x.is_positive() {
        return 0;
    }
    vp_nat(p, &x.numer().abs()) - vp_nat(p, x.denom())
}

/// The Legendre symbol `(a / p)` for an odd prime `p`: 0, 1 or -1.
pub fn legendre_symbol(a: &BigInt, p: i64) -> i64 {
    let pb = BigInt::from(p);
    let a_mod = a.mod_floor(&pb);
    if a_mod.is_zero() {
        return 0;
    }
    let e = BigInt::from((p - 1) / 2);
    if a_mod.modpow(&e, &pb).is_one() {
        1
    } else {
        -1
    }
}

/// The p-adic unit sign: the Legendre symbol of the p-free part of a positive rational.
pub fn up_rat(p: i64, x: &Q) -> Q {
    if !x.is_positive() {
        return q0();
    }
    let num_part = pp_part_nat(p, &x.numer().abs());
    let den_part = pp_part_nat(p, x.denom());
    qi(legendre_symbol(&(num_part * den_part), p))
}

/// `z` is a p-leading coordinate of `u`: `v_p(|z|^2) < v_p(||u||^2)`.
pub fn is_lead_p_coord(p: i64, z: &GaussRat, u: &GVec) -> bool {
    let ns_z = z.norm_sq();
    ns_z.is_positive() && vp_rat(p, &ns_z) < vp_rat(p, &u.norm_sq())
}

/// `up(|z|^2) up(||u||^2)`.
pub fn coord_sign_p(p: i64, z: &GaussRat, u: &GVec) -> Q {
    up_rat(p, &z.norm_sq()) * up_rat(p, &u.norm_sq())
}

/// `sp`: the {-1, 0, 1}-valued zero-weight frame residual for an inert prime `p = 3 (mod 4)`.
pub fn sp(p: i64, u: &GVec) -> Q {
    let ns = u.norm_sq();
    if vp_rat(p, &ns) % 2 == 0 {
        return q0();
    }
    if is_lead_p_coord(p, &u.x, u) {
        return coord_sign_p(p, &u.x, u);
    }
    if is_lead_p_coord(p, &u.y, u) {
        return coord_sign_p(p, &u.y, u);
    }
    coord_sign_p(p, &u.z, u)
}

/// `s3 = sp 3`.
pub fn s3(u: &GVec) -> Q {
    sp(3, u)
}

/// `s3LeadX`: `s3` restricted to x-leading odd-`v3` rays.
pub fn s3_lead_x(u: &GVec) -> Q {
    let ns = u.norm_sq();
    if vp_rat(3, &ns) % 2 != 0 && is_lead_p_coord(3, &u.x, u) {
        return coord_sign_p(3, &u.x, u);
    }
    q0()
}

/// `s3LeadAll`: `s3` restricted to odd-`v3` rays where all three coordinates lead.
pub fn s3_lead_all(u: &GVec) -> Q {
    let ns = u.norm_sq();
    if vp_rat(3, &ns) % 2 != 0
        && is_lead_p_coord(3, &u.x, u)
        && is_lead_p_coord(3, &u.y, u)
        && is_lead_p_coord(3, &u.z, u)
    {
        return coord_sign_p(3, &u.x, u);
    }
    q0()
}

/// `exoticQi3`: the nonnegative {0, 1/3, 2/3}-valued non-quadratic frame function `(1 + s3)/3`.
pub fn exotic_qi3(u: &GVec) -> Q {
    if !u.is_non_zero() {
        return q0();
    }
    (q1() + s3(u)) / qi(3)
}

/// `sp 7`.
pub fn sp7(u: &GVec) -> Q {
    sp(7, u)
}

/// `sp 11`.
pub fn sp11(u: &GVec) -> Q {
    sp(11, u)
}

/// `dedekindRayCut`: 1 when `3 |u.y|^4 > ||u||^4`, else 0. Scale invariant and pointwise
/// ray-continuous on Q(i)^3 minus 0, but not uniformly so across the irrational cone.
pub fn dedekind_ray_cut(u: &GVec) -> Q {
    let uy = u.y.norm_sq();
    let un = u.norm_sq();
    if qi(3) * (&uy * &uy) > &un * &un {
        q1()
    } else {
        q0()
    }
}

/// The step bound `theta > 0` of `dedekindRayCut_eventually_const` at `v0`: `delta = theta^2`
/// is a local-constancy radius for [`dedekind_ray_cut`].
pub fn dedekind_local_constancy_theta(v0: &GVec) -> Check<Q> {
    if !v0.is_non_zero() {
        fail!("v0 must be nonzero");
    }
    let n = v0.norm_sq();
    let y = v0.y.norm_sq();
    let gap = (qi(3) * (&y * &y) - &n * &n).abs();
    if !gap.is_positive() {
        fail!("Expected positive irrational-cone gap at v0={}", v0.repr());
    }
    let c_bound = qi(4) * (qi(2) * &n + q1()) + q1();
    let eta = qmin(q1(), gap / c_bound);
    let m_bound = qi(2) * n + qi(6);
    Ok(eta / m_bound)
}

/// The radius `delta = theta^2` of `dedekindRayCut_eventually_const`.
pub fn dedekind_local_constancy_radius(v0: &GVec) -> Check<Q> {
    let t = dedekind_local_constancy_theta(v0)?;
    Ok(&t * &t)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact::q;
    use crate::rays::*;

    #[test]
    fn valuations_and_symbols() {
        assert_eq!(vp_rat(3, &q(18, 5)), 2);
        assert_eq!(vp_rat(3, &q(5, 27)), -3);
        assert_eq!(vp_rat(3, &q(-9, 1)), 0);
        assert_eq!(legendre_symbol(&BigInt::from(2), 3), -1);
        assert_eq!(legendre_symbol(&BigInt::from(2), 7), 1);
        assert_eq!(legendre_symbol(&BigInt::from(14), 7), 0);
        assert_eq!(up_rat(3, &qi(6)), qi(-1));
    }

    #[test]
    fn residuals_on_witnesses() {
        assert_eq!(s3(&witness_111()), qi(1));
        assert_eq!(s3_lead_all(&witness_111()), qi(1));
        assert_eq!(s3_lead_all(&witness_neg211()), qi(-1));
        for (_, a) in nine_anchors() {
            assert_eq!(s3(&a), qi(0));
        }
        assert_eq!(exotic_qi3(&witness_111()), q(2, 3));
        assert_eq!(exotic_qi3(&witness_neg211()), qi(0));
        assert_eq!(exotic_qi3(&GVec::ints(0, 0, 0)), qi(0));
    }

    #[test]
    fn dedekind_cut_jumps_across_the_cone() {
        assert_eq!(dedekind_ray_cut(&GVec::ints(0, 1, 0)), qi(1));
        assert_eq!(dedekind_ray_cut(&GVec::ints(1, 1, 0)), qi(0));
        assert!(dedekind_local_constancy_radius(&tomo_e1()).unwrap().is_positive());
        assert!(dedekind_local_constancy_theta(&GVec::ints(0, 0, 0)).is_err());
    }
}
