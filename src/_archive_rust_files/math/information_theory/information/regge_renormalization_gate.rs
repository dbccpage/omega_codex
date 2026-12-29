//! Exact rational oracle for Path 5 (`DER-16578`),
//! mirroring `fm/lean/WitnessedDifference/ReggeRenormalizationGate.lean`.
//!
//! Pairs exact dyadic discrete Ricci recovery (`R_0 + C_reg / 4^n`) and
//! Schwarz-lantern / torus-cap negative controls against finite `ReggeSqLinkPres`
//! obstruction (`tri_sq_holonomy_gate`, non-factoring area/deficit collisions,
//! and bare-shadow erasure under `F-02`).
//!
//! Strictly exact `BigInt` / `BigRational` arithmetic; zero floating point.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    NonPositiveAreaScale,
    InvalidStep { step: u32, max: u32 },
    DivisionByZero,
    NonRegularParameter { name: &'static str, value: u64, min_required: u64 },
}

pub const MAX_REFINEMENT_STEP: u32 = 30;

fn pow4_u128(n: u32) -> Result<BigInt, Refused> {
    if n > MAX_REFINEMENT_STEP {
        return Err(Refused::InvalidStep {
            step: n,
            max: MAX_REFINEMENT_STEP,
        });
    }
    let p = 4u128.pow(n);
    Ok(BigInt::from(p))
}

/// Exact dyadic recovered Ricci curvature: `R_0 + C_reg / 4^n`.
pub fn dyadic_ricci_recovered(
    r0: &BigRational,
    c_reg: &BigRational,
    n: u32,
) -> Result<BigRational, Refused> {
    let denom = BigRational::from_integer(pow4_u128(n)?);
    if denom.is_zero() {
        return Err(Refused::DivisionByZero);
    }
    Ok(r0 + c_reg / denom)
}

/// Exact irregular deficit-per-area mimic: `kappa * 4^n` (`4x` blow-up per dyadic step for `kappa > 0`).
pub fn irregular_deficit_per_area(kappa: &BigRational, n: u32) -> Result<BigRational, Refused> {
    let scale = BigRational::from_integer(pow4_u128(n)?);
    Ok(kappa * scale)
}

/// Evaluates torus-cap curvature density `((1/2)^2) / ((3*(1/3))^2 * (3 / (16 * n_tc^4))) = 4 * n_tc^4 / 3`
/// and Schwarz lantern lower bound `A_lat >= n_sl / 4` under uniform equilateral faces.
pub fn shape_regularity_negative_controls(
    n_tc: u64,
    n_sl: u64,
    n_hem: u64,
) -> Result<(BigRational, BigRational, (BigRational, BigRational)), Refused> {
    if n_tc < 3 {
        return Err(Refused::NonRegularParameter {
            name: "n_tc",
            value: n_tc,
            min_required: 3,
        });
    }
    if n_sl < 64 {
        return Err(Refused::NonRegularParameter {
            name: "n_sl",
            value: n_sl,
            min_required: 64,
        });
    }
    if n_hem < 12 {
        return Err(Refused::NonRegularParameter {
            name: "n_hem",
            value: n_hem,
            min_required: 12,
        });
    }
    let tc_pow4 = BigInt::from(n_tc).pow(4);
    let cap_curv = BigRational::new(BigInt::from(4) * tc_pow4, BigInt::from(3));
    let min_lantern_area = BigRational::new(BigInt::from(n_sl), BigInt::from(4));
    let hem_lo = BigRational::new(BigInt::from(1), BigInt::from(4) * BigInt::from(n_hem));
    let hem_hi = BigRational::new(BigInt::from(6), BigInt::from(n_hem));
    Ok((cap_curv, min_lantern_area, (hem_lo, hem_hi)))
}

/// Discrete 3-hinge + 1-square hybrid presentation gate (`TriSqLinks`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TriSqState {
    pub tri_hol_mod2: [bool; 3],
    pub sq_hol_mod2: bool,
    pub coupled_links: bool,
}

pub fn tri_sq_holonomy_gate(state: TriSqState) -> (bool, bool) {
    let tri_flat = !state.tri_hol_mod2[0] && !state.tri_hol_mod2[1] && !state.tri_hol_mod2[2];
    let closed = if state.coupled_links {
        tri_flat && !state.sq_hol_mod2
    } else {
        tri_flat
    };
    (closed, state.sq_hol_mod2)
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::Signed;

    #[test]
    fn test_dyadic_contraction_and_irregular_blowup() {
        let r0 = BigRational::new(BigInt::from(3), BigInt::from(1));
        let c_reg = BigRational::new(BigInt::from(5), BigInt::from(1));
        let err0 = (dyadic_ricci_recovered(&r0, &c_reg, 0).unwrap() - &r0).abs();
        let err1 = (dyadic_ricci_recovered(&r0, &c_reg, 1).unwrap() - &r0).abs();
        let err2 = (dyadic_ricci_recovered(&r0, &c_reg, 2).unwrap() - &r0).abs();
        assert_eq!(&err1 * BigRational::from_integer(BigInt::from(4)), err0);
        assert_eq!(&err2 * BigRational::from_integer(BigInt::from(4)), err1);

        let kappa = BigRational::new(BigInt::from(1), BigInt::from(1));
        let b0 = irregular_deficit_per_area(&kappa, 0).unwrap();
        let b1 = irregular_deficit_per_area(&kappa, 1).unwrap();
        assert_eq!(&b0 * BigRational::from_integer(BigInt::from(4)), b1);
    }

    #[test]
    fn test_shape_regularity_controls_and_tri_sq_gate() {
        let (cap, lantern, (lo, hi)) = shape_regularity_negative_controls(3, 64, 12).unwrap();
        assert_eq!(cap, BigRational::new(BigInt::from(108), BigInt::from(1)));
        assert_eq!(lantern, BigRational::new(BigInt::from(16), BigInt::from(1)));
        assert!(lo < hi);

        let (_, _, (large_lo, large_hi)) =
            shape_regularity_negative_controls(3, 64, (1u64 << 62) + 1).unwrap();
        let expected_large_lo = BigRational::new(
            BigInt::from(1),
            BigInt::from(4) * BigInt::from((1u64 << 62) + 1),
        );
        assert_eq!(large_lo, expected_large_lo);
        assert!(large_lo < large_hi);

        let free_sq = tri_sq_holonomy_gate(TriSqState {
            tri_hol_mod2: [false, false, false],
            sq_hol_mod2: true,
            coupled_links: false,
        });
        assert_eq!(free_sq, (true, true));
        let coupled_sq = tri_sq_holonomy_gate(TriSqState {
            tri_hol_mod2: [false, false, false],
            sq_hol_mod2: true,
            coupled_links: true,
        });
        assert_eq!(coupled_sq, (false, true));
        assert!(matches!(
            dyadic_ricci_recovered(&cap, &lantern, 31),
            Err(Refused::InvalidStep { step: 31, .. })
        ));
        assert!(matches!(
            shape_regularity_negative_controls(2, 64, 12),
            Err(Refused::NonRegularParameter { name: "n_tc", .. })
        ));
    }
}
