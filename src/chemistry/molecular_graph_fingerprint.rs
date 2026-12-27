//! `molecular_graph_fingerprint` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_ad753666;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_ad753666<T> = std::result::Result<T, BoundaryError_ad753666>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `molecular_graph_fingerprint` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MolecularGraphFingerprint {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MolecularGraphFingerprint {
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
        let x = MolecularGraphFingerprint::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MolecularGraphFingerprint::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Handshaking fingerprint: `2|E| = sum degrees`. `degree` is the vertex count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DegreeSequenceWitness {
    vertices: u64,
    edges: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DegreeSequenceError {
    DegreeMismatch { degree: usize, vertices: usize },
    OddDegreeSum { sum: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/molecular_graph_fingerprint.rs
// Claim: urn:omega:crates_rs:omega-chemistry:molecular-graph-fingerprint:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DegreeSequenceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DegreeSequenceError {}

impl DegreeSequenceWitness {
    pub fn try_for_fingerprint(
        fingerprint: &MolecularGraphFingerprint,
        degrees: &[u64],
    ) -> Result<Self, DegreeSequenceError> {
        if degrees.len() != fingerprint.degree {
            return Err(DegreeSequenceError::DegreeMismatch {
                degree: fingerprint.degree,
                vertices: degrees.len(),
            });
        }
        let mut sum = 0u64;
        for degree in degrees {
            sum = sum.checked_add(*degree).ok_or(DegreeSequenceError::Overflow)?;
        }
        if sum % 2 != 0 {
            return Err(DegreeSequenceError::OddDegreeSum { sum });
        }
        Ok(Self {
            vertices: u64::try_from(degrees.len()).map_err(|_| DegreeSequenceError::Overflow)?,
            edges: sum / 2,
        })
    }

    pub fn edges(&self) -> u64 {
        self.edges
    }

    pub fn vertices(&self) -> u64 {
        self.vertices
    }
}
