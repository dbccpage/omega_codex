//! Quarantined historical fixture-model constants (`mub6_constants.json`).
//!
//! AuthorityEffect: None.
//! These rational values (`37249/90000`, `85/9`, `1/1000`, `5001/1000`) are stored
//! fixture parameters rather than derived MUB(6) bounds. In particular, `base_gap = 37249/90000`
//! holds only on terms of a synthetic candidate-box restriction `|U[0,0]|^2 >= 81/100`,
//! which excludes every basis mutually unbiased to `I_6` (`|U[0,0]|^2 = 1/6`).

use num_rational::BigRational;
use num_traits::ToPrimitive;
use serde::{Deserialize, Serialize};
use engine_number_theory::rational::rq;

crate::fixture_set!(fixtures, "mub6_constants");

pub const UNVERIFIED_FIXTURE_PREMISE: bool = true;
pub const MUB_NONEXISTENCE_ESTABLISHED: bool = false;
pub const CANDIDATE_BOX_VACUOUS_REASON: &str =
    "base_gap 37249/90000 holds only on terms of |U[0,0]|^2 >= 81/100, which excludes all bases unbiased to I_6 (|U[0,0]|^2 = 1/6)";

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FixturePremiseMetadata {
    pub unverified_fixture_premise: bool,
    pub mub_nonexistence_established: bool,
    pub candidate_box_vacuous_reason: &'static str,
}

pub fn fixture_premise_metadata() -> FixturePremiseMetadata {
    FixturePremiseMetadata {
        unverified_fixture_premise: UNVERIFIED_FIXTURE_PREMISE,
        mub_nonexistence_established: MUB_NONEXISTENCE_ESTABLISHED,
        candidate_box_vacuous_reason: CANDIDATE_BOX_VACUOUS_REASON,
    }
}

/// Unverified fixture value (`37249/90000`); vacuous on bases unbiased to `I_6`.
pub fn base_gap() -> BigRational {
    fixtures().rational("base_gap")
}

/// Unverified fixture value (`85/9`); establishes no global Lipschitz bound on `U(6)`.
pub fn lipschitz_bound() -> BigRational {
    fixtures().rational("lipschitz_bound")
}

/// Unverified fixture mesh step (`1/1000`).
pub fn delta_certified() -> BigRational {
    fixtures().rational("delta_certified")
}

/// Arithmetic ratio `base_gap() / lipschitz_bound()` on unverified fixture values.
pub fn delta_crit() -> BigRational {
    base_gap() / lipschitz_bound()
}

/// Arithmetic product `lipschitz_bound() * delta_certified()` on unverified fixture values.
pub fn certified_erosion() -> BigRational {
    lipschitz_bound() * delta_certified()
}

/// Unverified fixture difference `base_gap() - certified_erosion()` (`12133/30000`).
pub fn certified_margin() -> BigRational {
    base_gap() - certified_erosion()
}

/// Unverified fixture multiple `6 * certified_margin()` (`12133/5000`).
pub fn circulation_gamma() -> BigRational {
    certified_margin() * rq(6, 1)
}

/// Unverified synthetic partition volume (`5001/1000`).
pub fn total_domain_volume() -> BigRational {
    fixtures().rational("total_domain_volume")
}

pub fn circulation_gamma_scaled(scale: i128) -> i128 {
    let gamma = circulation_gamma();
    let numer = gamma.numer().to_i128().expect("circulation gamma numerator fits i128");
    let denom = gamma.denom().to_i128().expect("circulation gamma denominator fits i128");
    (numer * scale).div_euclid(denom)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn derived_constants_match_the_recorded_values() {
        assert_eq!(delta_crit(), rq(37249, 850000));
        assert_eq!(certified_erosion(), rq(17, 1800));
        assert_eq!(certified_margin(), rq(12133, 30000));
        assert_eq!(circulation_gamma(), certified_margin() * rq(6, 1));
        assert_eq!(circulation_gamma(), rq(12133, 5000));
        assert_eq!(circulation_gamma_scaled(30000), 72798);
        assert_eq!(total_domain_volume(), rq(5001, 1000));
        assert!(delta_certified() < delta_crit());
        let meta = fixture_premise_metadata();
        assert!(meta.unverified_fixture_premise);
        assert!(!meta.mub_nonexistence_established);
    }
}

pub mod mub6_firewall {

    pub const FIREWALL: &str = "stated region only; mints no authority";
    pub const AUTHORITY_EFFECT: &str = "None";
}
