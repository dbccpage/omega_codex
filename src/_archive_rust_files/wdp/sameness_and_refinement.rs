//! Failed sameness versus interchangeability, and excess functions: loop, two-way,
//! triangle circulation, antisymmetrization, and the coboundary shift under raising.
//!
//! Port of `code/python/src/wdp/sameness_and_refinement.py` (reconstructed from the
//! Python). Predicates and excess functions are caller-supplied closures; the
//! functions evaluate them on the given points only.
//! AuthorityEffect: None.

use super::core_types::{invalid, rint, Outcome, Rat};

/// p and q are interchangeable iff same(p, r) = same(q, r) and same(r, p) = same(r, q)
/// for every r in the carrier.
pub fn is_interchangeable<T, F: Fn(&T, &T) -> bool>(same: F, p: &T, q: &T, carrier: &[T]) -> bool {
    carrier
        .iter()
        .all(|r| same(p, r) == same(q, r) && same(r, p) == same(r, q))
}

/// Result of [`verify_failed_sameness_properties`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FailedSameness {
    pub failed_predicate: bool,
    pub not_interchangeable: bool,
    pub distinct_presentations: bool,
    /// Whether same(p, q) == same(q, p) at this pair (false exposes an asymmetric predicate).
    pub symmetric_no_order: bool,
}

/// For a pair with same(p, q) false: interchangeability over the carrier, p != q, and
/// symmetry of the predicate at (p, q). Refuses a pair where same(p, q) holds.
pub fn verify_failed_sameness_properties<T: PartialEq, F: Fn(&T, &T) -> bool>(
    same: F,
    p: &T,
    q: &T,
    carrier: &[T],
) -> Outcome<FailedSameness> {
    if same(p, q) {
        return Err(invalid("Expected failed sameness on (p, q), got True"));
    }
    Ok(FailedSameness {
        failed_predicate: true,
        not_interchangeable: !is_interchangeable(&same, p, q, carrier),
        distinct_presentations: p != q,
        symmetric_no_order: same(p, q) == same(q, p),
    })
}

/// e(x, x).
pub fn loop_excess<T, E: Fn(&T, &T) -> Rat>(e: E, x: &T) -> Rat {
    e(x, x)
}

/// e(x, y) + e(y, x).
pub fn two_way_excess<T, E: Fn(&T, &T) -> Rat>(e: E, x: &T, y: &T) -> Rat {
    e(x, y) + e(y, x)
}

/// e(x, y) + e(y, z) + e(z, x).
pub fn triangle_circulation<T, E: Fn(&T, &T) -> Rat>(e: E, x: &T, y: &T, z: &T) -> Rat {
    e(x, y) + e(y, z) + e(z, x)
}

/// e(x, y) - e(y, x).
pub fn antisymmetrized_excess<T, E: Fn(&T, &T) -> Rat>(e: E, x: &T, y: &T) -> Rat {
    e(x, y) - e(y, x)
}

/// For e'(x, y) = e(x, y) + g(x) - g(y), checks that the antisymmetrized excess shifts
/// by 2(g(x) - g(y)) at this pair. The identity holds for all inputs by algebra.
pub fn verify_raising_maps_to_coboundary<T, E: Fn(&T, &T) -> Rat, G: Fn(&T) -> Rat>(
    e: E,
    g: G,
    x: &T,
    y: &T,
) -> bool {
    let (e_xy, e_yx, gx, gy) = (e(x, y), e(y, x), g(x), g(y));
    let delta = &e_xy - &e_yx;
    let delta_prime = (&e_xy + &gx - &gy) - (&e_yx + &gy - &gx);
    delta_prime - delta == rint(2) * (gx - gy)
}
