//! Interaction time of the supplied weak-field model, exact in the SI inputs.
//!
//! `χ = G ε_A ε_B T / (ħ R c⁴)`. With `ħ = h/2π` the time to `χ = π` is
//! `T_π = h R c⁴ / (2 G ε_A ε_B)`, so `π` drops out.

use crate::field::{rat, R};
use num_bigint::BigInt;
use num_traits::pow;

fn e10(n: i64, exp: i32) -> R {
    let p = R::from(pow(BigInt::from(10), exp.unsigned_abs() as usize));
    if exp < 0 {
        rat(n, 1) / p
    } else {
        rat(n, 1) * p
    }
}
/// Exact by definition of the SI.
pub fn planck_h() -> R {
    e10(662_607_015, -42)
}
/// Exact by definition of the SI.
pub fn light_speed() -> R {
    rat(299_792_458, 1)
}
/// CODATA 2022 central value `6.67430(15)e-11`; relative uncertainty `2.2e-5`.
pub fn newton_g() -> R {
    e10(667_430, -16)
}
fn c4() -> R {
    let c2 = light_speed() * light_speed();
    &c2 * &c2
}

/// Seconds until `χ = π` for energy gaps in joules at separation `r` metres.
pub fn seconds_to_pi(gap_a: &R, gap_b: &R, r: &R) -> R {
    planck_h() * r * c4() / (rat(2, 1) * newton_g() * gap_a * gap_b)
}

/// Gap product `ε_A ε_B` in J² needed to reach `χ = π` in `t` seconds.
pub fn gap_product_for(t: &R, r: &R) -> R {
    planck_h() * r * c4() / (rat(2, 1) * newton_g() * t)
}

/// `χ/π` for a dwell of `t` seconds.
pub fn chi_over_pi(gap_a: &R, gap_b: &R, r: &R, t: &R) -> R {
    t / seconds_to_pi(gap_a, gap_b, r)
}

/// Energy gap of a clock transition of frequency `hz`.
pub fn gap_of_frequency(hz: &R) -> R {
    planck_h() * hz
}
