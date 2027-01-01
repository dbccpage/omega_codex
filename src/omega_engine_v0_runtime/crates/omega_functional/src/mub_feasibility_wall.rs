//! Diagnostic normalized squared residual functional for MUB feasibility walls.
//!
//! This is not an exact rational Phi1 proof path. It owns the exact cyclotomic
//! wall scalars and the exact rational wall value, comparison and interval
//! attempt used by MUB cross-validation lanes, so solver crates do not define
//! their own obstruction functional. Optimizer output enters as rationals (a
//! float lane converts each value to its exact binary rational first); every
//! decision here is exact. The evidence kind still records where the values
//! came from: a tolerance comparison is a diagnostic, not a certificate.
//! No floating-point value is computed.

use num_traits::{One, Signed, Zero};
use omega_kernel::interval::Interval;
use omega_kernel::Exact;
use serde::{Deserialize, Serialize};
use thiserror::Error;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MubFeasibilityWallValue {
    pub target_probability: Exact,
    pub denominator: Exact,
    pub residual_square_sum: Exact,
    pub wall_value: Exact,
    pub obstruction_value: Exact,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum MubFeasibilityWallEvidenceKind {
    /// Values from a floating-point optimizer, compared within a tolerance.
    F64Diagnostic,
    IntervalCertificate,
    ExactCertificate,
}

#[deprecated(
    since = "0.1.0",
    note = "use MubFeasibilityWallEvidenceKind; this evidence-only alias is retained through 0.2.x"
)]
pub type MubFeasibilityWallAuthorityKind = MubFeasibilityWallEvidenceKind;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MubFeasibilityWallTargetComparison {
    pub target_obstruction_value: Exact,
    pub target_wall_value: Exact,
    pub obstruction_abs_error: Exact,
    pub wall_abs_error: Exact,
    pub tolerance: Exact,
    pub obstruction_matches: bool,
    pub wall_matches: bool,
    pub certified_digits: usize,
    #[serde(rename = "authority_kind")]
    pub evidence_kind: MubFeasibilityWallEvidenceKind,
    pub has_exact_certificate: bool,
    pub has_global_upper_bound_certificate: bool,
}

impl MubFeasibilityWallTargetComparison {
    #[deprecated(
        since = "0.1.0",
        note = "use evidence_kind; this evidence-only accessor is retained through 0.2.x"
    )]
    #[allow(deprecated)]
    pub const fn authority_kind(&self) -> MubFeasibilityWallAuthorityKind {
        self.evidence_kind
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MubFeasibilityWallScalarIntervalAttempt {
    pub name: &'static str,
    pub center: Exact,
    pub radius: Exact,
    pub lower: Exact,
    pub upper: Exact,
    pub target: Exact,
    pub contains_target: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MubFeasibilityWallDiagnosticIntervalAttempt {
    pub obstruction: MubFeasibilityWallScalarIntervalAttempt,
    pub wall: MubFeasibilityWallScalarIntervalAttempt,
    #[serde(rename = "authority_kind")]
    pub evidence_kind: MubFeasibilityWallEvidenceKind,
    pub certified_digits: usize,
    pub certifies_exact_value: bool,
    pub certifies_global_upper_bound: bool,
    pub note: &'static str,
}

impl MubFeasibilityWallDiagnosticIntervalAttempt {
    #[deprecated(
        since = "0.1.0",
        note = "use evidence_kind; this evidence-only accessor is retained through 0.2.x"
    )]
    #[allow(deprecated)]
    pub const fn authority_kind(&self) -> MubFeasibilityWallAuthorityKind {
        self.evidence_kind
    }
}

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum MubFeasibilityWallError {
    #[error("probability list is empty")]
    EmptyProbabilities,

    #[error("target probability must be defined and lie in [0, 1): {target_probability}")]
    InvalidTarget { target_probability: Exact },

    #[error("probability at index {index} has a zero denominator")]
    NonFiniteProbability { index: usize },

    #[error("wall aggregate is undefined or outside the declared normalization")]
    NonFiniteAggregate,

    #[error("comparison target {name} has a zero denominator")]
    InvalidComparisonTarget { name: &'static str },

    #[error("comparison tolerance must be defined and positive: {tolerance}")]
    InvalidTolerance { tolerance: Exact },

    #[error("square-root precision of {bits} bits is outside the supported range")]
    InvalidPrecision { bits: u32 },
}

fn defined(value: &Exact) -> bool {
    !value.denom().is_zero()
}

pub struct MubFeasibilityWallFunctional;

impl MubFeasibilityWallFunctional {
    /// Squared modulus sum of declared Q(zeta_24) coordinates.
    pub fn cyclotomic_squared_norm(
        values: &[omega_number_theory::cyclotomic::Cyc24],
    ) -> omega_number_theory::cyclotomic::Cyc24 {
        use omega_number_theory::cyclotomic::Cyc24;
        values.iter().fold(Cyc24::zero(), |sum, value| {
            sum.add(&value.mul(&value.conj()))
        })
    }

    /// Exact normalized wall value for the eighteen declared d=6 residuals.
    pub fn exact_d6_wall(
        residuals: &[omega_number_theory::cyclotomic::Cyc24],
    ) -> Result<omega_number_theory::cyclotomic::Cyc24, &'static str> {
        use omega_number_theory::{
            cyclotomic::Cyc24,
            rational::{ri, rq},
        };
        if residuals.len() != 18 {
            return Err("d6 wall requires eighteen residuals");
        }
        Ok(Cyc24::rat(ri(1))
            .sub(&Self::cyclotomic_squared_norm(residuals).mul(&Cyc24::rat(rq(6, 5)))))
    }

    /// Power-basis coefficient energy; it shares the residual zero-locus but
    /// is not the physical squared modulus or its margin.
    pub fn cyclotomic_coefficient_energy(
        values: &[omega_number_theory::cyclotomic::Cyc24],
    ) -> num_rational::BigRational {
        values
            .iter()
            .flat_map(|value| &value.a)
            .fold(num_rational::BigRational::zero(), |sum, coefficient| {
                sum + coefficient * coefficient
            })
    }

    /// Diagnostic curvature magnitudes in the declared wall normalization, as
    /// rational enclosures of `sqrt(residual_square_sum)` and
    /// `sqrt((1 - target_wall) * denominator)` at `precision_bits`.
    /// The target is supplied evidence; this does not prove a global minimum.
    pub fn curvature_floors(
        value: &MubFeasibilityWallValue,
        target_wall: &Exact,
        precision_bits: u32,
    ) -> Result<(Interval, Interval), MubFeasibilityWallError> {
        if !defined(target_wall)
            || target_wall > &Exact::one()
            || !defined(&value.residual_square_sum)
            || value.residual_square_sum.is_negative()
            || !defined(&value.denominator)
            || !value.denominator.is_positive()
        {
            return Err(MubFeasibilityWallError::NonFiniteAggregate);
        }
        let root = |x: &Exact| {
            omega_kernel::elementary::sqrt_enclosure(x, precision_bits).map_err(|_| {
                MubFeasibilityWallError::InvalidPrecision {
                    bits: precision_bits,
                }
            })
        };
        let native = root(&value.residual_square_sum)?;
        let target = root(&((Exact::one() - target_wall) * &value.denominator))?;
        Ok((native, target))
    }

    pub fn evaluate_probabilities(
        probabilities: &[Exact],
        target_probability: &Exact,
    ) -> Result<MubFeasibilityWallValue, MubFeasibilityWallError> {
        if probabilities.is_empty() {
            return Err(MubFeasibilityWallError::EmptyProbabilities);
        }
        if !defined(target_probability)
            || target_probability.is_negative()
            || target_probability >= &Exact::one()
        {
            return Err(MubFeasibilityWallError::InvalidTarget {
                target_probability: target_probability.clone(),
            });
        }
        let denominator = Exact::one() - target_probability;
        let mut residual_square_sum = Exact::zero();
        for (index, probability) in probabilities.iter().enumerate() {
            if !defined(probability) {
                return Err(MubFeasibilityWallError::NonFiniteProbability { index });
            }
            let residual = probability - target_probability;
            residual_square_sum += &residual * &residual;
        }
        let obstruction_value = &residual_square_sum / &denominator;
        let wall_value = Exact::one() - &obstruction_value;
        Ok(MubFeasibilityWallValue {
            target_probability: target_probability.clone(),
            denominator,
            residual_square_sum,
            wall_value,
            obstruction_value,
        })
    }

    /// Exact comparison of the wall value with supplied targets within a
    /// supplied tolerance. A tolerance match is diagnostic evidence only.
    pub fn compare_targets_diagnostic(
        value: &MubFeasibilityWallValue,
        target_obstruction_value: &Exact,
        target_wall_value: &Exact,
        tolerance: &Exact,
    ) -> Result<MubFeasibilityWallTargetComparison, MubFeasibilityWallError> {
        if !defined(target_obstruction_value) {
            return Err(MubFeasibilityWallError::InvalidComparisonTarget {
                name: "obstruction",
            });
        }
        if !defined(target_wall_value) {
            return Err(MubFeasibilityWallError::InvalidComparisonTarget { name: "wall" });
        }
        if !defined(tolerance) || !tolerance.is_positive() {
            return Err(MubFeasibilityWallError::InvalidTolerance {
                tolerance: tolerance.clone(),
            });
        }

        let obstruction_abs_error = (&value.obstruction_value - target_obstruction_value).abs();
        let wall_abs_error = (&value.wall_value - target_wall_value).abs();
        Ok(MubFeasibilityWallTargetComparison {
            target_obstruction_value: target_obstruction_value.clone(),
            target_wall_value: target_wall_value.clone(),
            obstruction_matches: &obstruction_abs_error <= tolerance,
            wall_matches: &wall_abs_error <= tolerance,
            obstruction_abs_error,
            wall_abs_error,
            tolerance: tolerance.clone(),
            certified_digits: decimal_digits_certified_by_tolerance(tolerance),
            evidence_kind: MubFeasibilityWallEvidenceKind::F64Diagnostic,
            has_exact_certificate: false,
            has_global_upper_bound_certificate: false,
        })
    }

    pub fn diagnostic_interval_attempt(
        value: &MubFeasibilityWallValue,
        comparison: &MubFeasibilityWallTargetComparison,
    ) -> Result<MubFeasibilityWallDiagnosticIntervalAttempt, MubFeasibilityWallError> {
        if !defined(&comparison.tolerance) || !comparison.tolerance.is_positive() {
            return Err(MubFeasibilityWallError::InvalidTolerance {
                tolerance: comparison.tolerance.clone(),
            });
        }

        Ok(MubFeasibilityWallDiagnosticIntervalAttempt {
            obstruction: scalar_interval_attempt(
                "Phi1",
                &value.obstruction_value,
                &comparison.tolerance,
                &comparison.target_obstruction_value,
            ),
            wall: scalar_interval_attempt(
                "W10",
                &value.wall_value,
                &comparison.tolerance,
                &comparison.target_wall_value,
            ),
            evidence_kind: MubFeasibilityWallEvidenceKind::F64Diagnostic,
            certified_digits: comparison.certified_digits,
            certifies_exact_value: false,
            certifies_global_upper_bound: false,
            note: "Diagnostic interval attempt only: endpoints are exact rational tolerance bounds around the value computed from optimizer output, not an exact proof of the wall and not a global wall certificate.",
        })
    }
}

fn scalar_interval_attempt(
    name: &'static str,
    center: &Exact,
    radius: &Exact,
    target: &Exact,
) -> MubFeasibilityWallScalarIntervalAttempt {
    let lower = center - radius;
    let upper = center + radius;
    MubFeasibilityWallScalarIntervalAttempt {
        name,
        contains_target: &lower <= target && target <= &upper,
        center: center.clone(),
        radius: radius.clone(),
        lower,
        upper,
        target: target.clone(),
    }
}

/// The largest `k >= 0` with `10^-k >= tolerance`, decided exactly.
fn decimal_digits_certified_by_tolerance(tolerance: &Exact) -> usize {
    if !defined(tolerance) || !tolerance.is_positive() {
        return 0;
    }
    let ten = Exact::from_integer(10.into());
    let mut scale = Exact::one();
    let mut digits = 0usize;
    while &(&scale / &ten) >= tolerance {
        scale /= &ten;
        digits += 1;
    }
    digits
}

// Origin: omega_engine/crates_rs/omega_functional/src/mub_feasibility_wall.rs
// Claim: urn:omega:crates_rs:omega-functional:mub-feasibility-wall:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Computational-Profile: Exact (BigRational; square roots enclosed by omega_kernel::elementary::sqrt_enclosure)
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: i64, d: i64) -> Exact {
        omega_kernel::exact(n, d)
    }

    fn sample() -> MubFeasibilityWallValue {
        MubFeasibilityWallFunctional::evaluate_probabilities(&[q(1, 5), q(0, 1)], &q(1, 10))
            .expect("defined wall value")
    }

    fn compared(tolerance: Exact) -> MubFeasibilityWallTargetComparison {
        MubFeasibilityWallFunctional::compare_targets_diagnostic(
            &sample(),
            &q(1, 45),
            &q(44, 45),
            &tolerance,
        )
        .expect("defined comparison")
    }

    #[test]
    fn evaluates_normalized_squared_mub_wall() {
        let value = sample();
        // (1/5 - 1/10)^2 + (1/10)^2 = 1/50; divided by 9/10 is 1/45.
        assert_eq!(value.residual_square_sum, q(1, 50));
        assert_eq!(value.obstruction_value, q(1, 45));
        assert_eq!(value.wall_value, q(44, 45));
        assert_eq!(value.denominator, q(9, 10));
    }

    #[test]
    fn compares_targets_with_f64_diagnostic_boundary() {
        let comparison = compared(q(1, 4_000_000_000));
        assert_eq!(
            comparison.evidence_kind,
            MubFeasibilityWallEvidenceKind::F64Diagnostic
        );
        assert!(comparison.obstruction_matches);
        assert!(comparison.wall_matches);
        assert_eq!(comparison.obstruction_abs_error, q(0, 1));
        assert_eq!(comparison.certified_digits, 9);
        assert!(!comparison.has_exact_certificate);
        assert!(!comparison.has_global_upper_bound_certificate);
        let near = MubFeasibilityWallFunctional::compare_targets_diagnostic(
            &sample(),
            &q(1, 44),
            &q(44, 45),
            &q(1, 1000),
        )
        .unwrap();
        assert!(near.obstruction_matches);
        let far = MubFeasibilityWallFunctional::compare_targets_diagnostic(
            &sample(),
            &q(1, 44),
            &q(44, 45),
            &q(1, 10_000),
        )
        .unwrap();
        assert!(!far.obstruction_matches);
        assert_eq!(far.certified_digits, 4);
    }

    #[test]
    fn builds_diagnostic_interval_attempt_without_exact_or_global_authority() {
        let comparison = compared(q(1, 4_000_000_000));
        let attempt =
            MubFeasibilityWallFunctional::diagnostic_interval_attempt(&sample(), &comparison)
                .expect("defined diagnostic interval attempt");
        assert_eq!(
            attempt.evidence_kind,
            MubFeasibilityWallEvidenceKind::F64Diagnostic
        );
        assert!(attempt.obstruction.contains_target);
        assert!(attempt.wall.contains_target);
        assert_eq!(attempt.certified_digits, comparison.certified_digits);
        assert!(!attempt.certifies_exact_value);
        assert!(!attempt.certifies_global_upper_bound);
    }

    #[test]
    fn curvature_floors_are_rational_enclosures() {
        let (native, target) =
            MubFeasibilityWallFunctional::curvature_floors(&sample(), &q(44, 45), 64).unwrap();
        // sqrt(1/50) on both sides, since (1 - 44/45) * 9/10 = 1/50.
        for interval in [&native, &target] {
            assert!(interval.lo() * interval.lo() <= q(1, 50));
            assert!(q(1, 50) <= interval.hi() * interval.hi());
        }
        assert!(MubFeasibilityWallFunctional::curvature_floors(&sample(), &q(2, 1), 64).is_err());
        assert!(MubFeasibilityWallFunctional::curvature_floors(&sample(), &q(0, 1), 0).is_err());
    }

    #[test]
    fn rejects_empty_probabilities() {
        assert!(matches!(
            MubFeasibilityWallFunctional::evaluate_probabilities(&[], &q(1, 10)),
            Err(MubFeasibilityWallError::EmptyProbabilities)
        ));
    }

    #[test]
    fn rejects_non_finite_probability() {
        let undefined = Exact::new_raw(1.into(), 0.into());
        assert!(matches!(
            MubFeasibilityWallFunctional::evaluate_probabilities(&[undefined], &q(1, 10)),
            Err(MubFeasibilityWallError::NonFiniteProbability { index: 0 })
        ));
    }

    #[test]
    fn rejects_non_finite_target_probability() {
        let undefined = Exact::new_raw(1.into(), 0.into());
        assert!(matches!(
            MubFeasibilityWallFunctional::evaluate_probabilities(&[q(1, 5)], &undefined),
            Err(MubFeasibilityWallError::InvalidTarget { .. })
        ));
    }

    #[test]
    fn rejects_target_probability_outside_unit_interval() {
        assert_eq!(
            MubFeasibilityWallFunctional::evaluate_probabilities(&[q(1, 5)], &q(1, 1)),
            Err(MubFeasibilityWallError::InvalidTarget {
                target_probability: q(1, 1)
            })
        );
        assert!(matches!(
            MubFeasibilityWallFunctional::evaluate_probabilities(&[q(1, 5)], &q(-1, 10)),
            Err(MubFeasibilityWallError::InvalidTarget { .. })
        ));
    }

    #[test]
    fn rejects_invalid_comparison_tolerance() {
        assert!(matches!(
            MubFeasibilityWallFunctional::compare_targets_diagnostic(
                &sample(),
                &q(1, 45),
                &q(44, 45),
                &q(0, 1),
            ),
            Err(MubFeasibilityWallError::InvalidTolerance { .. })
        ));
    }
}
