//! DER-84, DER-82. The capacity bound as an integer inequality and the two recovery
//! moves: the capacity law, the polarized pairing, reciprocity.
//!
//! Lean modules mirrored:
//! * `OmegaCodex.Recovery` (`fm/lean/Math/OmegaCodex/Recovery.lean`, DER-84): `sq_sum_le_twice`,
//!   `BitClause`, `chsh_sq_le_eight_of_bitClause`, `counting_table_violates_bitClause`,
//!   `all_agree_table_meets_bitClause`, `counting_table_capacity_eight`,
//!   `counting_account_violates_bitClause`, `CapacityConservation`, `UpperHalf`,
//!   `Doubling`, `Independent`, `pol`, `law_of_upper_half`, `cap_vzero`, `cap_vneg`,
//!   `cap_double`, `pol_symm`, `pol_add_left`, `pol_smul_left`, `pol_self`, `cap_expand`,
//!   `independent_iff_pol_zero`, `reciprocity_of_law`, `bit_clause_of_law`,
//!   `chsh_sq_le_eight_of_law`, `chsh_sq_le_eight_scaled_of_bitClause`.
//! * `WitnessedDifference.TwoMoves` (DER-82): `upper_implies_law`, `polar_additive`,
//!   `polar_additive_right`, `polar_int_homogeneous`, `four_N_linear_comb`,
//!   `law_implies_capacity_bound`, `law_implies_reciprocity`, `polar_is_the_readout`.
//!
//! Legacy source: new, no legacy source (neither Lean module records a legacy revision).
//!
//! The Lean theorems are conditional on the capacity law, which is a Prop there and is
//! not derived (admissions OWE-14, OWE-15 per the DAG entry). This file checks the
//! consequences on two declared capacities: the two-sector quadratic capacity
//! `u0^2 + u1^2`, which satisfies the law on the grid, and the counting capacity
//! `(|u0| + |u1|)^2`, which does not.
//!
//! Bound (task, comparison class, cost measure). Task: the four-probe readout total
//! `S = e00 + e01 + e10 - e11`. Comparison class: integer correlator tables meeting the
//! bit clause `(e00 + e10)^2 + (e01 - e11)^2 <= 4`. Measure: `S^2`, at most 8.
//!
//! A mechanised mirror on bounded integer grids, not a proof.

use super::counting_account::{vadd, vsmul, vsub, S2};

/// Lean `BitClause e00 e01 e10 e11`.
pub fn bit_clause(e00: i64, e01: i64, e10: i64, e11: i64) -> bool {
    (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) <= 4
}

/// The two-sector quadratic capacity (Lean `quadCapacity` of `OmegaCodex.Bridge`).
pub fn quad_capacity(u: S2) -> i64 {
    u.0 * u.0 + u.1 * u.1
}

/// Lean `pol cap u v = cap (u + v) - cap (u - v)`.
pub fn pol(cap: &dyn Fn(S2) -> i64, u: S2, v: S2) -> i64 {
    cap(vadd(u, v)) - cap(vsub(u, v))
}

/// Lean `CapacityConservation cap` on the listed stagings.
pub fn conserves_on(cap: &dyn Fn(S2) -> i64, pts: &[S2]) -> bool {
    pts.iter().all(|&u| pts.iter().all(|&v| cap(vadd(u, v)) + cap(vsub(u, v)) == 2 * (cap(u) + cap(v))))
}

/// Lean `UpperHalf cap` on the listed stagings.
pub fn upper_half_on(cap: &dyn Fn(S2) -> i64, pts: &[S2]) -> bool {
    pts.iter().all(|&u| pts.iter().all(|&v| cap(vadd(u, v)) + cap(vsub(u, v)) <= 2 * (cap(u) + cap(v))))
}

/// Lean `Independent cap u v`, decided for `|a| <= bound`, `0 < b <= bound`.
pub fn independent_bounded(cap: &dyn Fn(S2) -> i64, u: S2, v: S2, bound: i64) -> bool {
    (-bound..=bound).all(|a| {
        (1..=bound).all(|b| b * (b * (4 * cap(u))) <= 4 * cap(vadd(vsmul(b, u), vsmul(a, v))))
    })
}

#[cfg(test)]
mod tests {
    use super::super::counting_account::{count_capacity, pairing, E1, E2, FMINUS, FPLUS};
    use super::*;

    fn grid(r: i64) -> Vec<S2> {
        (-r..=r).flat_map(|a| (-r..=r).map(move |b| (a, b))).collect()
    }

    #[test]
    fn bit_clause_bound() {
        // sq_sum_le_twice and chsh_sq_le_eight_of_bitClause on tables with entries in -3..=3;
        // chsh_sq_le_eight_scaled_of_bitClause for D in 0..=4.
        let r = -3i64..=3;
        for e00 in r.clone() {
            for e01 in r.clone() {
                assert!((e00 + e01) * (e00 + e01) <= 2 * (e00 * e00 + e01 * e01));
                for e10 in r.clone() {
                    for e11 in r.clone() {
                        let s = e00 + e01 + e10 - e11;
                        if bit_clause(e00, e01, e10, e11) {
                            assert!(s * s <= 8);
                        }
                        let lhs = (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11);
                        for d in 0i64..=4 {
                            if lhs <= 4 * d {
                                assert!(s * s <= 8 * d);
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn counting_table_fixtures() {
        // counting_table_violates_bitClause, all_agree_table_meets_bitClause,
        // counting_table_capacity_eight, counting_account_violates_bitClause.
        assert!(!bit_clause(1, 1, 1, -1));
        assert!(bit_clause(1, 1, 1, 1));
        assert_eq!((1 + 1) * (1 + 1) + (1 - (-1)) * (1 - (-1)), 8);
        assert_eq!(1 + 1 + 1 - (-1), 4);
        assert!(!bit_clause(pairing(FPLUS, E1), pairing(FMINUS, E1), pairing(FPLUS, E2), pairing(FMINUS, E2)));
    }

    #[test]
    fn law_holds_for_quadratic_fails_for_counting() {
        // quadCapacity_conserves; countCapacity_violates_law at (e1, e2); the counting
        // capacity doubles (cap_double) yet fails the upper half (law_of_upper_half read
        // contrapositively).
        let g = grid(3);
        assert!(conserves_on(&quad_capacity, &g));
        assert!(!conserves_on(&count_capacity, &[E1, E2]));
        assert!(!upper_half_on(&count_capacity, &[E1, E2]));
        assert!(g.iter().all(|&u| count_capacity(vsmul(2, u)) == 4 * count_capacity(u)));
    }

    #[test]
    fn consequences_of_the_law() {
        // cap_vzero, cap_vneg, cap_double, pol_symm, pol_add_left, pol_add_right,
        // pol_smul_left, pol_self, cap_expand / four_N_linear_comb, and
        // law_implies_capacity_bound, for the quadratic capacity on a grid.
        let cap = quad_capacity;
        let g = grid(2);
        assert_eq!(cap((0, 0)), 0);
        for &u in &g {
            assert_eq!(cap((-u.0, -u.1)), cap(u));
            assert_eq!(cap(vsmul(2, u)), 4 * cap(u));
            assert_eq!(pol(&cap, u, u), 4 * cap(u));
            for &v in &g {
                let p = pol(&cap, u, v);
                assert_eq!(p, pol(&cap, v, u));
                assert_eq!(p, 4 * pairing(u, v));
                assert!(p * p <= 16 * (cap(u) * cap(v)));
                for t in -3i64..=3 {
                    assert_eq!(pol(&cap, vsmul(t, u), v), t * p);
                }
                for &w in &g {
                    assert_eq!(pol(&cap, vadd(u, v), w), pol(&cap, u, w) + pol(&cap, v, w));
                    assert_eq!(pol(&cap, u, vadd(v, w)), p + pol(&cap, u, w));
                }
                for a in -2i64..=2 {
                    for b in -2i64..=2 {
                        assert_eq!(
                            4 * cap(vadd(vsmul(b, u), vsmul(a, v))),
                            b * (b * (4 * cap(u))) + 2 * (b * (a * p)) + a * (a * (4 * cap(v)))
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn independence_iff_pol_zero() {
        // independent_iff_pol_zero and reciprocity_of_law for the quadratic capacity:
        // on the grid, bounded independence coincides with pol = 0 and is symmetric.
        // The bound 12 on (a, b) exceeds what any failing pair of this grid needs.
        let cap = quad_capacity;
        let g = grid(2);
        for &u in &g {
            for &v in &g {
                let ind = independent_bounded(&cap, u, v, 12);
                assert_eq!(ind, pol(&cap, u, v) == 0, "u={u:?} v={v:?}");
                assert_eq!(ind, independent_bounded(&cap, v, u, 12));
            }
        }
    }

    #[test]
    fn polar_is_the_readout_one_sector() {
        // TwoMoves on the one-sector comparison (carrier Int, cost |x|, N x = x^2):
        // the law holds, polar u v = 4 u v, and that is the symmetric additive pairing
        // with diagonal 4 N (polar_is_the_readout).
        let n = |x: i64| x * x;
        for u in -5i64..=5 {
            for v in -5i64..=5 {
                assert_eq!(n(u + v) + n(u - v), 2 * (n(u) + n(v)));
                let polar = n(u + v) - n(u - v);
                assert_eq!(polar, 4 * u * v);
                assert!(polar * polar <= 16 * (n(u) * n(v)));
            }
        }
    }

    #[test]
    fn bit_clause_of_law_fixture() {
        // bit_clause_of_law / chsh_sq_le_eight_of_law with cap = quadratic capacity and the
        // additive probes f = first coordinate, g = second coordinate (f^2, g^2 <= cap):
        // every pair u, v of capacity at most 1 meets the bit clause and S^2 <= 8.
        let f = |u: S2| u.0;
        let gg = |u: S2| u.1;
        let small: Vec<S2> = grid(2).into_iter().filter(|u| quad_capacity(*u) <= 1).collect();
        assert_eq!(small.len(), 5);
        for &u in &small {
            for &v in &small {
                assert!(bit_clause(f(u), gg(u), f(v), gg(v)));
                let s = f(u) + gg(u) + f(v) - gg(v);
                assert!(s * s <= 8);
            }
        }
    }
}
