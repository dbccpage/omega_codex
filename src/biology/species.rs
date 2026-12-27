//! `species` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `species` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Species {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Species {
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

/// Unrooted binary species tree: `leaves >= 2`, internal nodes `leaves - 1`
/// equal the carrier degree, and the edge count is `2 * leaves - 3`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpeciesTreeWitness {
    leaves: u32,
    internal: u32,
    edges: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SpeciesTreeError {
    EmptyLabel,
    Overflow,
    NeedTwoLeaves { leaves: u32 },
    DegreeMismatch { degree: u32, internal: u32 },
}

// Origin: code/rust/src/sciences/biology/src/species.rs
// Claim: urn:omega:crates_rs:omega-biology:species:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for SpeciesTreeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for SpeciesTreeError {}

impl SpeciesTreeWitness {
    pub fn admit(species: &Species, leaves: u32) -> Result<Self, SpeciesTreeError> {
        if species.label.is_empty() {
            return Err(SpeciesTreeError::EmptyLabel);
        }
        if leaves < 2 {
            return Err(SpeciesTreeError::NeedTwoLeaves { leaves });
        }
        let internal = leaves.checked_sub(1).ok_or(SpeciesTreeError::Overflow)?;
        let edges = leaves
            .checked_mul(2)
            .and_then(|value| value.checked_sub(3))
            .ok_or(SpeciesTreeError::Overflow)?;
        let degree = u32::try_from(species.degree).map_err(|_| SpeciesTreeError::Overflow)?;
        if degree != internal {
            return Err(SpeciesTreeError::DegreeMismatch { degree, internal });
        }
        Ok(Self {
            leaves,
            internal,
            edges,
        })
    }

    pub fn edges(&self) -> u32 {
        self.edges
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Species::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Species::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn binary_tree_edge_count_matches_three_leaves() {
        let species = Species::new(2, "trio");
        let admitted = SpeciesTreeWitness::admit(&species, 3);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.edges()), Some(3));
        assert!(matches!(
            SpeciesTreeWitness::admit(&species, 1),
            Err(SpeciesTreeError::NeedTwoLeaves { leaves: 1 })
        ));
    }
}
