//! GS-003: trace distance of diagonal density matrices and the triangle
//! benchmark.
//!
//! Ported from `code/python/src/gauge_selection/gs003_observer_geometries.py`
//! (omega_codex, 2026-11-12). Reconstructed; no legacy Rust matched.
//!
//! For diagonal (commuting) states the trace distance is the total-variation
//! distance of the diagonals. The benchmark's `phi_1_1` is computed by the
//! exact LP in `po::dual_certifier`; its `phi_2_1_sq` is the GS-002 closed form
//! evaluated, not an optimisation. The Python field
//! `linear_separation_bound = (1 + D)/2` is renamed
//! [`TriangleObserverBenchmark::equal_prior_success_probability`]: for two
//! commuting states with equal priors `(1 + D)/2` is the optimal
//! discrimination success probability, and the old name described nothing the
//! code computes.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::One;
use engine_finite_probability::{error::ClassicalShadowError, simplex::ProbabilitySimplex};

use super::gs002_so_k::so_k_cycle_obstruction_norm;
use crate::po::core_types::{qr, qv, Outcome, RationalMatrix, Refused};
use crate::po::dual_certifier::solve_projection_obstruction;

/// `(1/2) sum_i |p_i - r_i|` for two diagonals of equal length `>= 2` with
/// non-negative entries summing to 1 (refused otherwise).
pub fn helstrom_trace_distance(rho0: &[BigRational], rho1: &[BigRational]) -> Outcome<BigRational> {
    if rho0.len() != rho1.len() {
        return Err(Refused::invalid(format!(
            "Density matrices dimension mismatch: {} != {}",
            rho0.len(),
            rho1.len()
        )));
    }
    if rho0.len() < 2 {
        return Err(Refused::invalid("Density matrices must have dimension >= 2"));
    }
    let states = [
        ProbabilitySimplex::try_new(rho0.to_vec()),
        ProbabilitySimplex::try_new(rho1.to_vec()),
    ];
    if states.iter().any(|state| matches!(state, Err(ClassicalShadowError::NegativeEntry { .. }))) {
        return Err(Refused::invalid(
            "Density matrix diagonal entries must be non-negative",
        ));
    }
    let invalid_state = |error| match error {
        ClassicalShadowError::NotNormalized { .. } => {
            Refused::invalid("Density matrices must have unit trace")
        }
        other => Refused::invalid(format!("Invalid density matrix diagonal: {other}")),
    };
    let [left, right] = states;
    let left = left.map_err(&invalid_state)?;
    let right = right.map_err(invalid_state)?;
    left.total_variation(&right).map_err(|error| Refused::invalid(error.to_string()))
}

/// Qubit case: both diagonals of length 2.
pub fn helstrom_trace_distance_qubit(rho0: &[BigRational], rho1: &[BigRational]) -> Outcome<BigRational> {
    if rho0.len() != 2 || rho1.len() != 2 {
        return Err(Refused::invalid("Qubit states must have 2 diagonal entries"));
    }
    helstrom_trace_distance(rho0, rho1)
}

/// `(Phi_{1,1}, Phi_{2,1}^2)` on the directed 3-cycle: `Phi_{1,1}` is the sum
/// of the exact l1 distances of the x-channel cochain `(1,0,0)` and the
/// y-channel cochain `(0,1,0)` to coboundaries; `Phi_{2,1}^2` is the GS-002
/// closed form on edge vectors `(1,0), (0,1), (0,0)` with unit weights.
pub fn triangle_separation_benchmark() -> Outcome<(BigRational, BigRational)> {
    let d0 = RationalMatrix::from_i64(&[&[-1, 1, 0], &[0, -1, 1], &[1, 0, -1]]);
    let x = solve_projection_obstruction(&d0, &qv(&[1, 0, 0]), None)?;
    let y = solve_projection_obstruction(&d0, &qv(&[0, 1, 0]), None)?;
    let phi_1_1 = x.primal_value + y.primal_value;
    let edges = vec![qv(&[1, 0]), qv(&[0, 1]), qv(&[0, 0])];
    let phi_2_1_sq = so_k_cycle_obstruction_norm(&edges, &qv(&[1, 1, 1]))?;
    Ok((phi_1_1, phi_2_1_sq))
}

/// Benchmark values; see the module documentation for the renamed field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TriangleObserverBenchmark {
    pub phi_1_1: BigRational,
    pub phi_2_1_sq: BigRational,
    pub helstrom_trace_distance: BigRational,
    pub equal_prior_success_probability: BigRational,
}

/// [`triangle_separation_benchmark`] plus the trace distance `D` of
/// `diag(1,0,0)` and `diag(0,1,0)` and `(1 + D)/2`.
pub fn compute_triangle_observer_benchmark() -> Outcome<TriangleObserverBenchmark> {
    let (phi_1_1, phi_2_1_sq) = triangle_separation_benchmark()?;
    let d = helstrom_trace_distance(&qv(&[1, 0, 0]), &qv(&[0, 1, 0]))?;
    let p = qr(1, 2) * (BigRational::one() + &d);
    Ok(TriangleObserverBenchmark {
        phi_1_1,
        phi_2_1_sq,
        helstrom_trace_distance: d,
        equal_prior_success_probability: p,
    })
}


#[cfg(test)]
mod ownership_tests {
    use super::*;
    use crate::po::core_types::{q, RefusalCode};
    use num_bigint::BigInt;

    #[test]
    fn exact_diagonal_distances_use_the_probability_contract() {
        let mixed = vec![qr(1, 2), qr(1, 2)];
        assert_eq!(helstrom_trace_distance(&mixed, &mixed).unwrap(), q(0));
        assert_eq!(helstrom_trace_distance(&qv(&[1, 0, 0]), &qv(&[0, 0, 1])).unwrap(), q(1));
        assert_eq!(
            helstrom_trace_distance_qubit(&[qr(3, 4), qr(1, 4)], &[qr(1, 4), qr(3, 4)]).unwrap(),
            qr(1, 2)
        );
        assert_eq!(
            helstrom_trace_distance(&[qr(1, 2), qr(1, 3), qr(1, 6)], &[qr(1, 3), qr(1, 3), qr(1, 3)]).unwrap(),
            qr(1, 6)
        );
    }

    #[test]
    fn exact_distance_keeps_denominators_beyond_fixed_width() {
        let denominator = BigInt::one() << 200usize;
        let left = vec![
            BigRational::new(1.into(), denominator.clone()),
            BigRational::new(&denominator - 1, denominator.clone()),
        ];
        let right = vec![
            BigRational::new(2.into(), denominator.clone()),
            BigRational::new(&denominator - 2, denominator.clone()),
        ];
        assert_eq!(
            helstrom_trace_distance(&left, &right).unwrap(),
            BigRational::new(1.into(), denominator)
        );
    }

    fn invalid_message(left: &[BigRational], right: &[BigRational]) -> String {
        let error = helstrom_trace_distance(left, right).unwrap_err();
        assert_eq!(error.code, RefusalCode::InvalidInput);
        error.message
    }

    #[test]
    fn domain_refusal_order_and_nonunit_mass_refusal_are_preserved() {
        assert_eq!(
            invalid_message(&qv(&[2, -1]), &qv(&[1])),
            "Density matrices dimension mismatch: 2 != 1"
        );
        for state in [Vec::new(), qv(&[1])] {
            assert_eq!(invalid_message(&state, &state), "Density matrices must have dimension >= 2");
        }
        for (left, right) in [(qv(&[2, 0]), qv(&[2, -1])), (qv(&[2, -1]), qv(&[2, 0]))] {
            assert_eq!(invalid_message(&left, &right), "Density matrix diagonal entries must be non-negative");
        }
        for (left, right) in [(qv(&[2, 0]), qv(&[1, 0])), (qv(&[1, 0]), qv(&[2, 0]))] {
            assert_eq!(invalid_message(&left, &right), "Density matrices must have unit trace");
        }
        let error = helstrom_trace_distance_qubit(&qv(&[2, -1, 0]), &qv(&[1])).unwrap_err();
        assert_eq!(error.code, RefusalCode::InvalidInput);
        assert_eq!(error.message, "Qubit states must have 2 diagonal entries");
    }

    #[test]
    fn malformed_raw_diagonals_are_refused_before_distance_arithmetic() {
        for denominator in [0, -2] {
            let invalid = vec![BigRational::new_raw(1.into(), denominator.into()), qr(1, 2)];
            let valid = vec![qr(1, 2), qr(1, 2)];
            for (left, right) in [(&invalid, &valid), (&valid, &invalid)] {
                assert!(invalid_message(left, right).contains("nonpositive rational denominator"));
            }
        }
    }

    #[test]
    fn triangle_keeps_its_equal_prior_physical_interpretation() {
        let benchmark = compute_triangle_observer_benchmark().unwrap();
        assert_eq!(benchmark.helstrom_trace_distance, q(1));
        assert_eq!(benchmark.equal_prior_success_probability, q(1));
        assert_eq!(benchmark.phi_1_1, q(2));
        assert_eq!(benchmark.phi_2_1_sq, q(2));
    }
}
