//! Exact rational schedules for the H1/H2/H3a prompt comparisons.
//!
//! AuthorityEffect: None. A sufficient stop is one comparison on the declared
//! carriers. It is not a necessary condition and not a device or complexity theorem.
//! Core arithmetic uses `engine_number_theory::Rational` (`num_rational::BigRational`).
//! No `f64`.

use engine_number_theory::{ri, Rational};
use num_traits::Pow;

use crate::repair_limit::repair_capacity_t;

/// Declared integer carriers. Denominators of zero make the ratio undefined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H1Schedule {
    pub delta0: u32,
    pub sigma_v: u32,
    pub gamma_num: u32,
    pub gamma_den: u32,
    pub tau_num: u32,
    pub tau_den: u32,
    pub snr_num: u32,
    pub snr_den: u32,
    pub length: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H2Account {
    pub n: u32,
    pub d: u32,
    pub b_dec: u32,
    pub lambda_burst: u32,
    pub depth: u32,
    pub p_cool: u32,
}

fn ru(n: u32) -> Rational {
    ri(i64::from(n))
}

pub fn residual_gap(s: &H1Schedule) -> Rational {
    ru(s.delta0) - ru(s.sigma_v)
}

pub fn no_positive_residual(s: &H1Schedule) -> bool {
    s.delta0 == 0 || residual_gap(s) <= ri(0)
}

/// `(Δ₀ - σ_V)^L` and `(γ_num/γ_den)*(τ_num/τ_den)*Δ₀^L`, when both ratios are defined
/// and the residual gap is positive. `None` is not domination.
pub fn cleared_exp_and_exposure(s: &H1Schedule) -> Option<(Rational, Rational)> {
    if s.delta0 == 0 || s.gamma_den == 0 || s.tau_den == 0 || residual_gap(s) <= ri(0) {
        return None;
    }
    let exp_piece = residual_gap(s).pow(s.length);
    let exposure = (ru(s.gamma_num) / ru(s.gamma_den)) * (ru(s.tau_num) / ru(s.tau_den));
    let scaled = exposure * ru(s.delta0).pow(s.length);
    Some((exp_piece, scaled))
}

pub fn exp_dominated_by_exposure(s: &H1Schedule) -> bool {
    match cleared_exp_and_exposure(s) {
        Some((exp_piece, scaled)) => exp_piece <= scaled,
        None => false,
    }
}

pub fn snr_not_above_declared_line(s: &H1Schedule) -> bool {
    s.snr_den == 0 || s.snr_num <= s.snr_den
}

pub fn h1_sufficient_stop(s: &H1Schedule) -> bool {
    no_positive_residual(s) || exp_dominated_by_exposure(s) || snr_not_above_declared_line(s)
}

pub fn quarter() -> H1Schedule {
    H1Schedule {
        delta0: 2,
        sigma_v: 1,
        gamma_num: 1,
        gamma_den: 1,
        tau_num: 1,
        tau_den: 4,
        snr_num: 3,
        snr_den: 1,
        length: 3,
    }
}

pub fn sixteenth() -> H1Schedule {
    H1Schedule {
        tau_den: 16,
        ..quarter()
    }
}

pub fn low_snr() -> H1Schedule {
    H1Schedule {
        snr_num: 1,
        snr_den: 2,
        ..sixteenth()
    }
}

pub fn closed_gap() -> H1Schedule {
    H1Schedule {
        sigma_v: 2,
        ..quarter()
    }
}

pub fn zero_gamma() -> H1Schedule {
    H1Schedule {
        gamma_den: 0,
        ..quarter()
    }
}

pub fn zero_tau() -> H1Schedule {
    H1Schedule {
        tau_den: 0,
        ..quarter()
    }
}

pub fn zero_snr() -> H1Schedule {
    H1Schedule {
        snr_den: 0,
        ..quarter()
    }
}

pub fn length_zero() -> H1Schedule {
    H1Schedule {
        length: 0,
        ..quarter()
    }
}

/// `None` when `d` does not fit in `usize` or the capacity does not fit in `u32`.
/// A failed conversion is not a slot count.
pub fn repair_slots(a: &H2Account) -> Option<u32> {
    let d = usize::try_from(a.d).ok()?;
    u32::try_from(repair_capacity_t(d)).ok()
}

/// `B_dec * slots - (N * d) * (λ * depth)` in `Rational`.
/// `None` when `repair_slots` does not convert. The product is not wrapped.
pub fn decoder_margin(a: &H2Account) -> Option<Rational> {
    let slots = ru(repair_slots(a)?);
    let syndrome = ru(a.n) * ru(a.d);
    let burst = ru(a.lambda_burst) * ru(a.depth);
    Some(ru(a.b_dec) * slots - syndrome * burst)
}

pub fn cooling_margin(a: &H2Account) -> Rational {
    ru(a.p_cool) - ru(a.n) * ru(a.depth)
}

/// `None` when the decoder product is undefined because the slot count did not convert.
pub fn h2_sufficient_stop(a: &H2Account) -> Option<bool> {
    Some(decoder_margin(a)? < ri(0) || cooling_margin(a) < ri(0))
}

pub fn d2_burst() -> H2Account {
    H2Account {
        n: 4,
        d: 2,
        b_dec: 8,
        lambda_burst: 1,
        depth: 1,
        p_cool: 100,
    }
}

pub fn d2_idle() -> H2Account {
    H2Account {
        lambda_burst: 0,
        ..d2_burst()
    }
}

pub fn d31_idle() -> H2Account {
    H2Account {
        d: 31,
        lambda_burst: 0,
        ..d2_burst()
    }
}

pub fn d7_heavy() -> H2Account {
    H2Account {
        n: 8,
        d: 7,
        b_dec: 1,
        lambda_burst: 2,
        depth: 4,
        p_cool: 1000,
    }
}

pub fn cool_short() -> H2Account {
    H2Account {
        n: 4,
        d: 31,
        b_dec: 100,
        lambda_burst: 0,
        depth: 5,
        p_cool: 1,
    }
}

pub fn bit(b: bool) -> u32 {
    u32::from(b)
}

pub fn weight3(a: bool, b: bool, c: bool) -> u32 {
    bit(a) + bit(b) + bit(c)
}

pub fn parity3(a: bool, b: bool, c: bool) -> bool {
    a ^ b ^ c
}

pub fn certificate_holds(
    claimed_weight: u32,
    claimed_odd: bool,
    a: bool,
    b: bool,
    c: bool,
) -> bool {
    weight3(a, b, c) == claimed_weight && parity3(a, b, c) == claimed_odd
}

pub fn even_weight(a: bool, b: bool) -> bool {
    (bit(a) + bit(b)).is_multiple_of(2)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quarter_meets_exposure_and_sixteenth_misses_it() {
        let (q_exp, q_scaled) = cleared_exp_and_exposure(&quarter())
            .expect("quarter has a positive residual and positive denominators");
        let (s_exp, s_scaled) = cleared_exp_and_exposure(&sixteenth())
            .expect("sixteenth has a positive residual and positive denominators");
        assert!(q_exp <= q_scaled);
        assert!(s_exp > s_scaled);
        assert!(exp_dominated_by_exposure(&quarter()));
        assert!(!exp_dominated_by_exposure(&sixteenth()));
        assert!(h1_sufficient_stop(&quarter()));
        assert!(!h1_sufficient_stop(&sixteenth()));
    }

    #[test]
    fn closed_gap_and_low_snr_are_not_the_exposure_comparison() {
        assert!(cleared_exp_and_exposure(&closed_gap()).is_none());
        assert!(no_positive_residual(&closed_gap()));
        assert!(!exp_dominated_by_exposure(&closed_gap()));
        assert!(!snr_not_above_declared_line(&closed_gap()));
        assert!(h1_sufficient_stop(&closed_gap()));
        assert!(
            cleared_exp_and_exposure(&low_snr())
                .expect("low SNR keeps a positive residual and positive exposure denominators")
                .0
                > ri(0)
        );
        assert!(snr_not_above_declared_line(&low_snr()));
        assert!(!no_positive_residual(&low_snr()));
        assert!(!exp_dominated_by_exposure(&low_snr()));
        assert!(h1_sufficient_stop(&low_snr()));
    }

    #[test]
    fn zero_denominators_and_length_zero_are_not_domination() {
        assert!(cleared_exp_and_exposure(&zero_gamma()).is_none());
        assert!(!exp_dominated_by_exposure(&zero_gamma()));
        assert!(cleared_exp_and_exposure(&zero_tau()).is_none());
        assert!(!exp_dominated_by_exposure(&zero_tau()));
        assert!(snr_not_above_declared_line(&zero_snr()));
        let (z_exp, z_scaled) = cleared_exp_and_exposure(&length_zero())
            .expect("length 0 keeps a positive residual and positive denominators");
        assert!(z_exp > z_scaled);
        assert!(!exp_dominated_by_exposure(&length_zero()));
    }

    #[test]
    fn h2_accounts_pin_slots_margins_and_stops() {
        assert_eq!(
            repair_slots(&d2_burst()).expect("distance 2 converts to a slot count"),
            0
        );
        assert_eq!(
            repair_slots(&d2_idle()).expect("distance 2 converts to a slot count"),
            0
        );
        assert_eq!(
            repair_slots(&d31_idle()).expect("distance 31 converts to a slot count"),
            15
        );
        assert_eq!(
            repair_slots(&d7_heavy()).expect("distance 7 converts to a slot count"),
            3
        );
        assert_eq!(
            decoder_margin(&d2_burst()).expect("distance 2 converts to a decoder margin"),
            ri(-8)
        );
        assert_eq!(
            decoder_margin(&d2_idle()).expect("distance 2 converts to a decoder margin"),
            ri(0)
        );
        assert_eq!(h2_sufficient_stop(&d2_idle()), Some(false));
        assert_eq!(
            decoder_margin(&d7_heavy()).expect("distance 7 converts to a decoder margin"),
            ri(-445)
        );
        assert_eq!(h2_sufficient_stop(&d31_idle()), Some(false));
        assert_eq!(h2_sufficient_stop(&d7_heavy()), Some(true));
        assert_eq!(cooling_margin(&cool_short()), ri(-19));
        assert_eq!(
            decoder_margin(&cool_short()).expect("distance 31 converts to a decoder margin"),
            ri(1500)
        );
        assert_eq!(h2_sufficient_stop(&cool_short()), Some(true));
    }

    #[test]
    fn stale_parity_certificate_dies_on_one_flip_and_even_weight_has_boolean_sides() {
        assert!(certificate_holds(1, true, true, false, false));
        assert!(!certificate_holds(1, true, false, false, false));
        assert!(!certificate_holds(1, false, true, false, false));
        assert!(!certificate_holds(1, false, true, true, false));
        assert!(even_weight(false, false));
        assert!(even_weight(true, true));
        assert!(!even_weight(true, false));
    }
}
