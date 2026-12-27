//! `residual_block` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_6ec4cffd;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_6ec4cffd<T> = std::result::Result<T, BoundaryError_6ec4cffd>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `residual_block` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ResidualBlock {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ResidualBlock {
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

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ResidualBlock::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ResidualBlock::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResidualForward {
    width: u64,
    outputs: Vec<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResidualError { Empty, Width, Overflow, Identity }

// Origin: code/rust/src/sciences/machine_learning/src/residual_block.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:residual-block:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ResidualError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ResidualError {}

impl ResidualForward {
    /// `y_i = skip_i + delta_i` and `y_i - skip_i = delta_i`.
    pub fn try_forward(skip: &[i64], delta: &[i64]) -> Result<Self, ResidualError> {
        if skip.is_empty() {
            return Err(ResidualError::Empty);
        }
        if skip.len() != delta.len() {
            return Err(ResidualError::Width);
        }
        let mut outputs = Vec::new();
        for index in 0..skip.len() {
            let skip_i = skip.get(index).copied().ok_or(ResidualError::Width)?;
            let delta_i = delta.get(index).copied().ok_or(ResidualError::Width)?;
            let y_i = skip_i.checked_add(delta_i).ok_or(ResidualError::Overflow)?;
            let back = y_i.checked_sub(skip_i).ok_or(ResidualError::Overflow)?;
            if back != delta_i {
                return Err(ResidualError::Identity);
            }
            outputs.push(y_i);
        }
        Ok(Self { width: u64::try_from(outputs.len()).map_err(|_| ResidualError::Overflow)?, outputs })
    }

    pub fn outputs(&self) -> &[i64] { &self.outputs }
    pub fn width(&self) -> u64 { self.width }
}

#[cfg(test)]
mod residual_checks {
    use super::*;

    #[test]
    fn skip_plus_delta_round_trips() {
        let forward = ResidualForward::try_forward(&[1, -2], &[3, 4]);
        assert!(matches!(forward, Ok(f) if f.width() == 2 && f.outputs() == [4, 2]));
    }

    #[test]
    fn unequal_widths_are_refused() {
        assert!(matches!(ResidualForward::try_forward(&[1], &[1, 2]), Err(ResidualError::Width)));
    }
}
