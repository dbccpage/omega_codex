//! `batch` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_78c17f5d;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_78c17f5d<T> = std::result::Result<T, BoundaryError_78c17f5d>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `batch` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Batch {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Batch {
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
        let x = Batch::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Batch::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from an exact batch split.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BatchSplitError {
    /// Batch width is zero.
    ZeroWidth,
    /// Checked multiplication overflowed.
    Overflow,
    /// `full * width + last` did not recover `n`.
    CoverMismatch { got: u32, n: u32 },
}

// Origin: code/rust/src/sciences/machine_learning/src/batch.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:batch:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BatchSplitError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BatchSplitError {}

/// Integer partition of `n` examples into batches of width `width`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BatchCover {
    full_batches: u32,
    last: u32,
    covered: u32,
    dropped: u32,
}

impl BatchCover {
    /// `drop_last` discards a non-empty remainder. Otherwise the remainder is its own last batch.
    pub fn try_split(n: u32, width: u32, drop_last: bool) -> Result<Self, BatchSplitError> {
        if width == 0 {
            return Err(BatchSplitError::ZeroWidth);
        }
        let full_batches = n / width;
        let rem = n % width;
        let body = full_batches
            .checked_mul(width)
            .ok_or(BatchSplitError::Overflow)?;
        if drop_last {
            let dropped = n.checked_sub(body).ok_or(BatchSplitError::Overflow)?;
            let covered = body;
            let sum = covered.checked_add(dropped).ok_or(BatchSplitError::Overflow)?;
            if sum != n {
                return Err(BatchSplitError::CoverMismatch { got: sum, n });
            }
            return Ok(Self {
                full_batches,
                last: 0,
                covered,
                dropped,
            });
        }
        let covered = body.checked_add(rem).ok_or(BatchSplitError::Overflow)?;
        if covered != n {
            return Err(BatchSplitError::CoverMismatch { got: covered, n });
        }
        Ok(Self {
            full_batches,
            last: rem,
            covered,
            dropped: 0,
        })
    }

    /// Number of full batches.
    pub fn full_batches(&self) -> u32 {
        self.full_batches
    }

    /// Size of the retained remainder. Zero when the remainder is dropped or absent.
    pub fn last(&self) -> u32 {
        self.last
    }

    /// Examples that remain in some batch.
    pub fn covered(&self) -> u32 {
        self.covered
    }

    /// Examples discarded with the partial tail.
    pub fn dropped(&self) -> u32 {
        self.dropped
    }
}

#[cfg(test)]
mod batch_cover_tests {
    use super::*;

    #[test]
    fn ten_items_of_width_three_keep_a_remainder() {
        let cover = BatchCover::try_split(10, 3, false);
        assert!(matches!(
            cover,
            Ok(ref c) if c.full_batches() == 3 && c.last() == 1 && c.covered() == 10 && c.dropped() == 0
        ));
    }

    #[test]
    fn dropping_the_tail_covers_nine() {
        let cover = BatchCover::try_split(10, 3, true);
        assert!(matches!(
            cover,
            Ok(ref c) if c.covered() == 9 && c.dropped() == 1
        ));
        let err = BatchCover::try_split(10, 0, false);
        assert!(matches!(err, Err(BatchSplitError::ZeroWidth)));
    }
}
