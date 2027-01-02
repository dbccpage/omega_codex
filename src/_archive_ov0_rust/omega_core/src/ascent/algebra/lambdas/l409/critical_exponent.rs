//! L409 — Critical Exponent Judge
//!
//! **Operator:** Measures universality class at phase transitions.
//!
//! Near a critical point, observables scale as power laws:
//! χ ~ |T - Tc|^(-γ), ξ ~ |T - Tc|^(-ν), etc.

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CriticalProfile {
    /// Measured critical exponents.
    pub measured: Vec<(String, f64)>,
    /// Expected exponents for the claimed universality class.
    pub expected: Vec<(String, f64)>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CriticalVerdict {
    pub max_deviation: f64,
    pub mean_deviation: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_critical_exponents(profile: &CriticalProfile) -> CriticalVerdict {
    if profile.measured.is_empty() || profile.expected.is_empty() {
        return CriticalVerdict {
            max_deviation: 0.0,
            mean_deviation: 0.0,
            verdict: GovernanceVerdict::Pass,
        };
    }

    let mut max_dev = 0.0f64;
    let mut sum_dev = 0.0f64;
    let mut count = 0usize;

    for (name, m_val) in &profile.measured {
        if let Some((_, e_val)) = profile.expected.iter().find(|(n, _)| n == name) {
            let dev = (m_val - e_val).abs();
            max_dev = max_dev.max(dev);
            sum_dev += dev;
            count += 1;
        }
    }

    let mean_dev = if count > 0 {
        sum_dev / count as f64
    } else {
        0.0
    };

    let verdict = if max_dev < 0.05 {
        GovernanceVerdict::Pass
    } else if max_dev < 0.15 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CriticalVerdict {
        max_deviation: max_dev,
        mean_deviation: mean_dev,
        verdict,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ising_class() {
        let p = CriticalProfile {
            measured: vec![("gamma".into(), 1.24), ("nu".into(), 0.63)],
            expected: vec![("gamma".into(), 1.237), ("nu".into(), 0.630)],
        };
        assert_eq!(
            judge_critical_exponents(&p).verdict,
            GovernanceVerdict::Pass
        );
    }
}
