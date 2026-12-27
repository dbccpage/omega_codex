//! `mutation` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `mutation` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Mutation {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Mutation {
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

/// Edit census on a sequence whose length is the carrier degree.
/// Substitutions and deletions cannot consume more sites than exist.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MutationEditWitness {
    sites: u32,
    weight: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MutationEditError {
    EmptyLabel,
    Overflow,
    EditExceedsCarrier { consuming: u32, sites: u32 },
}

// Origin: code/rust/src/sciences/biology/src/mutation.rs
// Claim: urn:omega:crates_rs:omega-biology:mutation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MutationEditError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MutationEditError {}

impl MutationEditWitness {
    pub fn admit(
        mutation: &Mutation,
        substitutions: u32,
        insertions: u32,
        deletions: u32,
    ) -> Result<Self, MutationEditError> {
        if mutation.label.is_empty() {
            return Err(MutationEditError::EmptyLabel);
        }
        let sites = u32::try_from(mutation.degree).map_err(|_| MutationEditError::Overflow)?;
        let consuming = substitutions
            .checked_add(deletions)
            .ok_or(MutationEditError::Overflow)?;
        if consuming > sites {
            return Err(MutationEditError::EditExceedsCarrier { consuming, sites });
        }
        let weight = consuming
            .checked_add(insertions)
            .ok_or(MutationEditError::Overflow)?;
        Ok(Self { sites, weight })
    }

    pub fn weight(&self) -> u32 {
        self.weight
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Mutation::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Mutation::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn edits_cannot_consume_more_sites_than_the_carrier() {
        let mutation = Mutation::new(5, "snp");
        let admitted = MutationEditWitness::admit(&mutation, 2, 1, 1);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.weight()), Some(4));
        assert!(matches!(
            MutationEditWitness::admit(&mutation, 4, 0, 2),
            Err(MutationEditError::EditExceedsCarrier {
                consuming: 6,
                sites: 5
            })
        ));
    }
}
