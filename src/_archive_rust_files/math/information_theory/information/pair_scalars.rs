//! DER-85, DER-80. Pair scalars `a + b sqrt 2`, readout non-selection (quartic and
//! conjugate rivals, the 625-pair grid), and the capacity fixtures of the bridge.
//!
//! Lean modules mirrored:
//! * `OmegaCodex.Bridge` (`fm/lean/Math/OmegaCodex/Bridge.lean`, DER-85): `Rt2`, `rt2mul`,
//!   `rt2conj`, `rt2pos`, `rt2lt`, `sqrt2_squares_to_two`, `conj_involutive`, `sqrt2_times`,
//!   `rt2double_add`, `gQuad`, `gConj`, `gMid2`, `cmpPlus`, `cmpMinus`,
//!   `quartic_rival_not_conserved`, `conjugate_state_divergence`,
//!   `conjugate_readout_reverses_order`, `cross_identity`, `quadratic_readout_conserves`,
//!   `quadratic_readout_sqrt2_homogeneous`, `quadratic_readout_conserves_normalized`,
//!   `conservation_on_grid`, `conjugate_sqrt2_homogeneous_on_grid`, `rt2mul_comm`,
//!   `rt2conj_mul`, `rt2mul_assoc`, `gConj_mul`, `gMid_not_multiplicative`,
//!   `polarization_identity`, `sum_sq_identity`, `no_integer_scalar_squares_to_two`,
//!   `shared_part_has_no_integer_normalizer`, `indefinite_capacity_conserves`,
//!   `weak_positivity_does_not_give_pairing`, `ratCap_conserves`, `ratF_bound`,
//!   `ratG_bound`, `rational_chsh_example_scaled`.
//! * `WitnessedDifference.ReadoutPlurality` (DER-80): `quadTotal`, `quartTotal`,
//!   `quadratic_conserved_two_sector`, `quartic_not_conserved_two_sector`, `qs2_weights`,
//!   `qs2_weights_nonneg`, `qs2_both_readouts_normalise`, `qs2_readouts_diverge`,
//!   `qs2_order_reversal`, `g_half_nonneg`, `g_half_two_sector_conserved`, `g_half_sq_ne`.
//!
//! Legacy source: new, no legacy source. The legacy trees hold `sqrt 2` scalars for other
//! purposes (for example
//! `anomalon/omega_engine/crates_rs/omega_linear_algebra/src/exact_field/`, revision
//! cdbd787a9f011d6e3391db12a04d3c9e5436e8a5); those are general exact-field types and
//! nothing is ported from them.
//!
//! No minimum or lower bound is stated here. The content is non-selection: several
//! readouts satisfy the same conservation checks, so the checks do not pick one.
//! A mechanised mirror on fixtures and bounded grids, not a proof; no physical claim.

use super::counting_account::S2;

/// Lean `Rt2`: the pair `(a, b)` read as `a + b sqrt 2` (also `QS2` of ReadoutPlurality).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rt2 {
    pub a: i64,
    pub b: i64,
}

pub const fn rt2(a: i64, b: i64) -> Rt2 {
    Rt2 { a, b }
}

pub const SQRT2: Rt2 = rt2(0, 1);

impl Rt2 {
    pub fn add(self, y: Rt2) -> Rt2 {
        rt2(self.a + y.a, self.b + y.b)
    }
    pub fn sub(self, y: Rt2) -> Rt2 {
        rt2(self.a - y.a, self.b - y.b)
    }
    pub fn mul(self, y: Rt2) -> Rt2 {
        rt2(self.a * y.a + 2 * (self.b * y.b), self.a * y.b + self.b * y.a)
    }
    pub fn conj(self) -> Rt2 {
        rt2(self.a, -self.b)
    }
    pub fn double(self) -> Rt2 {
        rt2(2 * self.a, 2 * self.b)
    }
    /// Lean `rt2pos`: decidable positivity of `a + b sqrt 2` by integer comparison.
    pub fn pos(self) -> bool {
        let (a, b) = (self.a, self.b);
        (a > 0 && (b >= 0 || 2 * (b * b) < a * a)) || (b > 0 && (a >= 0 || a * a < 2 * (b * b)))
    }
    /// Lean `rt2lt x y`.
    pub fn lt(self, y: Rt2) -> bool {
        y.sub(self).pos()
    }
    /// ReadoutPlurality `QS2.nonneg`.
    pub fn nonneg(self) -> bool {
        let (a, b) = (self.a, self.b);
        (a >= 0 && b >= 0) || (a >= 0 && b < 0 && 2 * b * b <= a * a) || (a < 0 && b >= 0 && a * a <= 2 * b * b)
    }
}

/// Lean `gQuad x = x^2`: the quadratic readout.
pub fn g_quad(x: Rt2) -> Rt2 {
    x.mul(x)
}
/// Lean `gConj x = (conj x)^2`: the conjugate readout.
pub fn g_conj(x: Rt2) -> Rt2 {
    x.conj().mul(x.conj())
}
/// Lean `gMid2 x = gQuad x + gConj x`: twice the midpoint readout.
pub fn g_mid2(x: Rt2) -> Rt2 {
    g_quad(x).add(g_conj(x))
}
/// ReadoutPlurality `g_half (a + b sqrt 2) = a^2 + 2 b^2`.
pub fn g_half(x: Rt2) -> i64 {
    x.a * x.a + 2 * (x.b * x.b)
}
/// Lean `cmpPlus x y = sqrt2 (x + y)`.
pub fn cmp_plus(x: Rt2, y: Rt2) -> Rt2 {
    SQRT2.mul(x.add(y))
}
/// Lean `cmpMinus x y = sqrt2 (x - y)`.
pub fn cmp_minus(x: Rt2, y: Rt2) -> Rt2 {
    SQRT2.mul(x.sub(y))
}

/// Lean `conservesOn g x y`.
pub fn conserves_on(g: &dyn Fn(Rt2) -> Rt2, x: Rt2, y: Rt2) -> bool {
    g(cmp_plus(x, y)).add(g(cmp_minus(x, y))) == g(x).add(g(y)).double().double()
}

/// ReadoutPlurality `quadTotal`.
pub fn quad_total(p: &[i64]) -> i64 {
    p.iter().map(|x| x * x).sum()
}
/// ReadoutPlurality `quartTotal`.
pub fn quart_total(p: &[i64]) -> i64 {
    p.iter().map(|x| x * x * x * x).sum()
}

/// Lean `indefiniteCapacity`.
pub fn indefinite_capacity(u: S2) -> i64 {
    u.0 * u.0 + 4 * (u.0 * u.1) + u.1 * u.1
}

#[cfg(test)]
mod tests {
    use super::super::counting_account::{vadd, vsub, E1, E2};
    use super::super::recovery_two_moves::{conserves_on as law_on, quad_capacity};
    use super::*;

    const GRID: [i64; 5] = [-2, -1, 0, 1, 2];

    fn pairs() -> Vec<Rt2> {
        GRID.iter().flat_map(|&p| GRID.iter().map(move |&q| rt2(p, q))).collect()
    }

    #[test]
    fn scalar_laws() {
        // sqrt2_squares_to_two, conj_involutive, sqrt2_times, rt2double_add, rt2mul_comm,
        // rt2conj_mul, rt2mul_assoc, gConj_mul on the 25-point grid.
        assert_eq!(SQRT2.mul(SQRT2), rt2(2, 0));
        let g = pairs();
        for &x in &g {
            assert_eq!(x.conj().conj(), x);
            assert_eq!(SQRT2.mul(x), rt2(2 * x.b, x.a));
            for &y in &g {
                assert_eq!(x.double().add(y.double()), x.add(y).double());
                assert_eq!(x.mul(y), y.mul(x));
                assert_eq!(x.mul(y).conj(), x.conj().mul(y.conj()));
                assert_eq!(g_conj(x.mul(y)), g_conj(x).mul(g_conj(y)));
                for &z in &g {
                    assert_eq!(x.mul(y).mul(z), x.mul(y.mul(z)));
                }
            }
        }
    }

    #[test]
    fn quartic_rival_not_conserved() {
        // Bridge quartic_rival_not_conserved; ReadoutPlurality
        // quadratic_conserved_two_sector, quartic_not_conserved_two_sector.
        assert_eq!(quad_total(&[3, 4, 0]), 25);
        assert_eq!(quart_total(&[3, 4, 0]), 337);
        assert_eq!(g_quad(rt2(0, 7)).add(g_quad(rt2(0, -1))), rt2(100, 0));
        assert_eq!(g_quad(g_quad(rt2(0, 7))).add(g_quad(g_quad(rt2(0, -1)))), rt2(9608, 0));
        assert_eq!(25 * (10 * 10), 100 * (5 * 5));
        assert_ne!(337i64 * 10_000, 9608 * 625);
        assert_eq!((337 * 4, 2402 * 4), (1348, 9608));
        assert_eq!(2 * quad_total(&[3, 4, 0]), 50);
        assert_eq!(quad_total(&[7, -1, 0]), 50);
        assert_eq!(4 * quart_total(&[3, 4, 0]), 1348);
        assert_eq!(quart_total(&[7, -1, 0]), 2402);
    }

    #[test]
    fn conjugate_state_divergence() {
        // Bridge conjugate_state_divergence; ReadoutPlurality qs2_weights,
        // qs2_weights_nonneg, qs2_both_readouts_normalise, qs2_readouts_diverge,
        // qs2_order_reversal.
        let (c1, c2) = (rt2(-3, -8), rt2(12, -2));
        assert_eq!((g_quad(c1), g_quad(c2)), (rt2(137, 48), rt2(152, -48)));
        assert_eq!((g_conj(c1), g_conj(c2)), (rt2(137, -48), rt2(152, 48)));
        assert_eq!(g_quad(c1).add(g_quad(c2)), rt2(289, 0));
        assert_eq!(g_conj(c1).add(g_conj(c2)), rt2(289, 0));
        assert_ne!(g_conj(c1), g_quad(c1));
        assert_eq!((g_mid2(c1), g_mid2(c2)), (rt2(274, 0), rt2(304, 0)));
        assert_eq!(g_mid2(c1).add(g_mid2(c2)), rt2(578, 0));
        assert_eq!((g_mid2(rt2(1, 1)), g_mid2(rt2(3, 2))), (rt2(6, 0), rt2(34, 0)));
        assert_ne!(6 * 6, 2 * 34);
        assert_eq!(rt2(3, 8).mul(rt2(3, 8)), rt2(137, 48));
        let (w1, w2) = (rt2(137, 48), rt2(152, -48));
        assert!(w1.nonneg() && w2.nonneg() && w1.conj().nonneg() && w2.conj().nonneg());
        assert!(w1.sub(w2).nonneg());
        assert!(!w1.conj().sub(w2.conj()).nonneg());
    }

    #[test]
    fn conjugate_readout_reverses_order() {
        let x = rt2(-1, 1);
        assert!(x.pos());
        assert!(x.lt(rt2(1, 0)));
        assert_eq!((g_conj(x), g_conj(rt2(1, 0))), (rt2(3, 2), rt2(1, 0)));
        assert!(rt2(1, 0).lt(rt2(3, 2)));
        assert_eq!(g_mid2(x), rt2(6, 0));
        assert!(rt2(2, 0).lt(rt2(6, 0)));
    }

    #[test]
    fn conservation_on_grid() {
        // conservation_on_grid: all three readouts conserve on the 625 pairs;
        // quadratic_readout_conserves, quadratic_readout_sqrt2_homogeneous,
        // conjugate_sqrt2_homogeneous_on_grid.
        let g = pairs();
        let mut count = 0;
        for &x in &g {
            assert_eq!(g_quad(SQRT2.mul(x)), g_quad(x).double());
            assert_eq!(g_conj(SQRT2.mul(x)), g_conj(x).double());
            for &y in &g {
                assert!(conserves_on(&g_quad, x, y));
                assert!(conserves_on(&g_conj, x, y));
                assert!(conserves_on(&g_mid2, x, y));
                assert_eq!(g_quad(x.add(y)).add(g_quad(x.sub(y))), g_quad(x).add(g_quad(y)).double());
                count += 1;
            }
        }
        assert_eq!(count, 625);
    }

    #[test]
    fn midpoint_not_multiplicative() {
        // gMid_not_multiplicative; g_half_sq_ne; g_half_nonneg; g_half_two_sector_conserved.
        let x = rt2(1, 1);
        assert_eq!(x.mul(x), rt2(3, 2));
        assert_ne!(g_mid2(x.mul(x)).double(), g_mid2(x).mul(g_mid2(x)));
        assert_eq!((g_half(x), g_half(x.mul(x))), (3, 17));
        assert_ne!(g_half(x.mul(x)), g_half(x) * g_half(x));
        for &u in &pairs() {
            assert!(g_half(u) >= 0);
            for &v in &pairs() {
                assert_eq!(g_half(u.add(v)) + g_half(u.sub(v)), 2 * (g_half(u) + g_half(v)));
            }
        }
    }

    #[test]
    fn integer_identities() {
        // cross_identity, polarization_identity, sum_sq_identity on -4..=4; the two
        // non-existence statements on the bounded range |s| <= 1000 (the Lean theorems
        // no_integer_scalar_squares_to_two and shared_part_has_no_integer_normalizer cover
        // every integer; this is a bounded check only).
        let r = -4i64..=4;
        for x in r.clone() {
            for y in r.clone() {
                assert_eq!((x + y) * (x + y) - (x - y) * (x - y), 4 * (x * y));
                assert_eq!((x + y) * (x + y) + (x - y) * (x - y), 2 * (x * x + y * y));
                for z in r.clone() {
                    for w in r.clone() {
                        assert_eq!((x + y) * (z + w) + (x - y) * (z - w), 2 * (x * z + y * w));
                    }
                }
            }
        }
        assert!((-1000i64..=1000).all(|s| s * s != 2 && s * s * 2 != 1));
    }

    #[test]
    fn capacity_fixtures() {
        // indefinite_capacity_conserves, weak_positivity_does_not_give_pairing,
        // ratCap_conserves, ratF_bound, ratG_bound, rational_chsh_example_scaled.
        let g: Vec<S2> = (-3..=3).flat_map(|a| (-3..=3).map(move |b| (a, b))).collect();
        assert!(law_on(&indefinite_capacity, &g));
        assert!(indefinite_capacity(E1) >= 0 && indefinite_capacity(E2) >= 0);
        assert!(indefinite_capacity(vadd(E1, E2)) >= 0);
        assert!(indefinite_capacity(vsub(E1, E2)) < 0);
        let rat_cap = |u: S2| 100 * quad_capacity(u);
        let rat_f = |u: S2| 7 * (u.0 + u.1);
        let rat_g = |u: S2| 7 * (u.0 - u.1);
        assert!(law_on(&rat_cap, &g));
        for &w in &g {
            assert!(rat_f(w) * rat_f(w) <= rat_cap(w));
            assert!(rat_g(w) * rat_g(w) <= rat_cap(w));
        }
        assert_eq!((rat_f(E1), rat_g(E1), rat_f(E2), rat_g(E2)), (7, 7, 7, -7));
        let s = rat_f(E1) + rat_g(E1) + rat_f(E2) - rat_g(E2);
        assert!(s * s <= 8 * (10 * 10));
        assert_eq!(s * s, 784);
        assert_eq!((rat_f(E1) + rat_f(E2)).pow(2) + (rat_g(E1) - rat_g(E2)).pow(2), 392);
        assert!(4 * (10 * 10) < 784);
    }
}
