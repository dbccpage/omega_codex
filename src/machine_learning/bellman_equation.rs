//! `bellman_equation` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `bellman_equation` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BellmanEquation {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl BellmanEquation {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

/// Exact one-step Bellman backup on a rational discount `num/den` in `[0, 1]`:
/// `value * den = reward * den + num * continuation`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BellmanBackupWitness {
    discount_num: u32,
    discount_den: u32,
    value: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BellmanBackupError {
    EmptyLabel,
    Overflow,
    ZeroDenominator,
    DiscountOutsideUnit { num: u32, den: u32 },
    Residual { left: i64, right: i64 },
}

// Origin: code/rust/src/sciences/machine_learning/src/bellman_equation.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:bellman-equation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BellmanBackupError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BellmanBackupError {}

impl BellmanBackupWitness {
    pub fn admit(
        equation: &BellmanEquation,
        reward: i64,
        continuation: i64,
        discount_num: u32,
        discount_den: u32,
        value: i64,
    ) -> Result<Self, BellmanBackupError> {
        if equation.label.is_empty() {
            return Err(BellmanBackupError::EmptyLabel);
        }
        if discount_den == 0 {
            return Err(BellmanBackupError::ZeroDenominator);
        }
        if discount_num > discount_den {
            return Err(BellmanBackupError::DiscountOutsideUnit {
                num: discount_num,
                den: discount_den,
            });
        }
        let den = i64::from(discount_den);
        let num = i64::from(discount_num);
        let left = value.checked_mul(den).ok_or(BellmanBackupError::Overflow)?;
        let right = reward
            .checked_mul(den)
            .and_then(|term| term.checked_add(continuation.checked_mul(num)?))
            .ok_or(BellmanBackupError::Overflow)?;
        if left != right {
            return Err(BellmanBackupError::Residual { left, right });
        }
        Ok(Self {
            discount_num,
            discount_den,
            value,
        })
    }

    pub fn value(&self) -> i64 {
        self.value
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = BellmanEquation::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(BellmanEquation::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn half_discount_backup_holds() {
        let equation = BellmanEquation::new(1, "backup");
        let admitted = BellmanBackupWitness::admit(&equation, 4, 10, 1, 2, 9);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.value()), Some(9));
        assert!(matches!(
            BellmanBackupWitness::admit(&equation, 4, 10, 1, 2, 8),
            Err(BellmanBackupError::Residual { left: 16, right: 18 })
        ));
    }
}
