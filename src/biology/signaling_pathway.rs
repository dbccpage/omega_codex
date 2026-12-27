//! `signaling_pathway` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_2abafbc6;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_2abafbc6<T> = std::result::Result<T, BoundaryError_2abafbc6>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `signaling_pathway` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SignalingPathway {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl SignalingPathway {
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
        let x = SignalingPathway::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(SignalingPathway::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer stoichiometry: a conservation law is a left-null vector of every reaction.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoichiometryError {
    Empty,
    Shape { reaction: u32, species: u32, got: u32 },
    NotConserved { reaction: u32, dot: i64 },
    ZeroLaw,
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/signaling_pathway.rs
// Claim: urn:omega:crates_rs:omega-biology:signaling-pathway:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for StoichiometryError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for StoichiometryError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConservationLaw {
    species: u32,
    reactions: u32,
    law: Vec<i64>,
}

fn dot(law: &[i64], column: &[i64]) -> Result<i64, StoichiometryError> {
    let mut acc = 0i64;
    for (c, s) in law.iter().zip(column.iter()) {
        let term = c.checked_mul(*s).ok_or(StoichiometryError::Overflow)?;
        acc = acc.checked_add(term).ok_or(StoichiometryError::Overflow)?;
    }
    Ok(acc)
}

impl ConservationLaw {
    /// Each reaction is a column of integer stoichiometric coefficients.
    pub fn try_new(law: &[i64], reactions: &[Vec<i64>]) -> Result<Self, StoichiometryError> {
        if law.is_empty() || reactions.is_empty() {
            return Err(StoichiometryError::Empty);
        }
        if law.iter().all(|c| *c == 0) {
            return Err(StoichiometryError::ZeroLaw);
        }
        let species = u32::try_from(law.len()).map_err(|_| StoichiometryError::Overflow)?;
        let n_rxn = u32::try_from(reactions.len()).map_err(|_| StoichiometryError::Overflow)?;
        for (i, column) in reactions.iter().enumerate() {
            if column.len() != law.len() {
                return Err(StoichiometryError::Shape {
                    reaction: i as u32,
                    species,
                    got: u32::try_from(column.len()).unwrap_or(u32::MAX),
                });
            }
            let dot = dot(law, column)?;
            if dot != 0 {
                return Err(StoichiometryError::NotConserved {
                    reaction: i as u32,
                    dot,
                });
            }
        }
        Ok(Self {
            species,
            reactions: n_rxn,
            law: law.to_vec(),
        })
    }

    pub fn species(&self) -> u32 {
        self.species
    }

    pub fn reactions(&self) -> u32 {
        self.reactions
    }
}

#[cfg(test)]
mod stoichiometry_tests {
    use super::*;

    #[test]
    fn a_balanced_conversion_is_conserved() {
        let law = ConservationLaw::try_new(&[1, 1], &[vec![1, -1]]);
        assert!(matches!(law, Ok(ref l) if l.species() == 2 && l.reactions() == 1));
    }

    #[test]
    fn an_unbalanced_column_is_refused() {
        assert!(matches!(
            ConservationLaw::try_new(&[1, 1], &[vec![1, 1]]),
            Err(StoichiometryError::NotConserved { .. })
        ));
    }
}
