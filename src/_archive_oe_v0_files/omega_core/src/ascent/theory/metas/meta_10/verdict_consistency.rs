//! --- yaml
//! title: Verdict Consistency
//! file_name: verdict_consistency.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! L153 — Verdict Consistency Verifier
//!
//! **Operator:** Verifies that a sequence of verdicts respects lattice ordering.
//!
//! The verdict lattice is: Pass ≤ Warn ≤ Halt.
//! A trace of verdicts is consistent if it never decreases when the underlying
//! severity metric increases (monotonicity of the judge).
//!
//! ```text
//! verify: (Vec<(severity, verdict)>) → ConsistencyVerdict
//! ```

use serde::{Deserialize, Serialize};

/// Verdict level (lattice ordering: Pass < Warn < Halt).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum VerdictLevel {
    Pass = 0,
    Warn = 1,
    Halt = 2,
}

/// A severity-verdict pair.
#[derive(Debug, Clone)]
pub struct VerdictPoint {
    pub severity: f64,
    pub verdict: VerdictLevel,
}

/// Result of consistency verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConsistencyVerdict {
    pub is_monotone: bool,
    pub violation_count: usize,
    pub worst_violation: Option<(f64, f64)>,
    pub total_points: usize,
}

/// Verify that verdicts are monotone with respect to severity.
///
/// Sorts by severity, then checks that verdict level never decreases.
pub fn verify_monotonicity(points: &[VerdictPoint]) -> ConsistencyVerdict {
    if points.len() <= 1 {
        return ConsistencyVerdict {
            is_monotone: true,
            violation_count: 0,
            worst_violation: None,
            total_points: points.len(),
        };
    }

    let mut sorted: Vec<&VerdictPoint> = points.iter().collect();
    sorted.sort_by(|a, b| {
        a.severity
            .partial_cmp(&b.severity)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let mut violations = 0usize;
    let mut worst: Option<(f64, f64)> = None;

    {
        let mut __iter = (sorted.windows(2)).into_iter();
        loop {
            match __iter.next() {
                Some(window) => {
                    if window[1].verdict < window[0].verdict {
                        violations += 1;
                        let gap = window[1].severity - window[0].severity;
                        if worst.as_ref().map_or(true, |w| gap > w.1) {
                            worst = Some((window[0].severity, gap));
                        }
                    }
                }
                None => break,
            }
        }
    }

    ConsistencyVerdict {
        is_monotone: violations == 0,
        violation_count: violations,
        worst_violation: worst,
        total_points: points.len(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_monotone_verdicts() {
        let points = vec![
            VerdictPoint {
                severity: 0.1,
                verdict: VerdictLevel::Pass,
            },
            VerdictPoint {
                severity: 0.5,
                verdict: VerdictLevel::Warn,
            },
            VerdictPoint {
                severity: 0.9,
                verdict: VerdictLevel::Halt,
            },
        ];
        let v = verify_monotonicity(&points);
        assert!(v.is_monotone);
    }

    #[test]
    fn test_non_monotone_detected() {
        let points = vec![
            VerdictPoint {
                severity: 0.1,
                verdict: VerdictLevel::Halt,
            },
            VerdictPoint {
                severity: 0.9,
                verdict: VerdictLevel::Pass,
            },
        ];
        let v = verify_monotonicity(&points);
        assert!(!v.is_monotone);
        assert_eq!(v.violation_count, 1);
    }
}
