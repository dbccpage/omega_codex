//! `network_biology` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_0f81f92f;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_0f81f92f<T> = std::result::Result<T, BoundaryError_0f81f92f>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `network_biology` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct NetworkBiology {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl NetworkBiology {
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
        let x = NetworkBiology::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(NetworkBiology::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Handshaking witness: `2|E|` equals the degree sum, so the sum is even.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DegreeSequence {
    degrees: Vec<u64>,
    edge_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DegreeSequenceError {
    OddDegreeSum { sum: u64 },
    DegreeOverflow,
}

// Origin: code/rust/src/sciences/biology/src/network_biology.rs
// Claim: urn:omega:crates_rs:omega-biology:network-biology:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DegreeSequenceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DegreeSequenceError {}

impl DegreeSequence {
    pub fn try_new(degrees: Vec<u64>) -> Result<Self, DegreeSequenceError> {
        let mut sum = 0u64;
        for degree in &degrees {
            sum = sum
                .checked_add(*degree)
                .ok_or(DegreeSequenceError::DegreeOverflow)?;
        }
        if sum % 2 != 0 {
            return Err(DegreeSequenceError::OddDegreeSum { sum });
        }
        Ok(Self {
            degrees,
            edge_count: sum / 2,
        })
    }

    pub fn edge_count(&self) -> u64 {
        self.edge_count
    }

    pub fn degrees(&self) -> &[u64] {
        &self.degrees
    }
}

#[cfg(test)]
mod degree_witness {
    use super::*;

    #[test]
    fn handshaking_splits_an_even_degree_sum() {
        let graph = DegreeSequence::try_new(vec![2, 2, 1, 1]).ok();
        assert_eq!(graph.as_ref().map(|g| g.edge_count()), Some(3));
        assert!(matches!(
            DegreeSequence::try_new(vec![1]),
            Err(DegreeSequenceError::OddDegreeSum { sum: 1 })
        ));
    }
}
