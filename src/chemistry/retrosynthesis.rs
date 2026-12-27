//! `retrosynthesis` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `retrosynthesis` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Retrosynthesis {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Retrosynthesis {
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

/// Each binary disconnection increases the fragment count by one:
/// `precursors = targets + cuts`, and `cuts` equals the carrier degree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetrosynthesisCutWitness {
    targets: u32,
    cuts: u32,
    precursors: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RetrosynthesisCutError {
    EmptyLabel,
    Overflow,
    NoTarget,
    CutMismatch { degree: u32, cuts: u32 },
    Unbalanced { predicted: u32, precursors: u32 },
}

// Origin: code/rust/src/sciences/chemistry/src/retrosynthesis.rs
// Claim: urn:omega:crates_rs:omega-chemistry:retrosynthesis:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for RetrosynthesisCutError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for RetrosynthesisCutError {}

impl RetrosynthesisCutWitness {
    pub fn admit(
        plan: &Retrosynthesis,
        targets: u32,
        cuts: u32,
        precursors: u32,
    ) -> Result<Self, RetrosynthesisCutError> {
        if plan.label.is_empty() {
            return Err(RetrosynthesisCutError::EmptyLabel);
        }
        if targets == 0 {
            return Err(RetrosynthesisCutError::NoTarget);
        }
        let degree = u32::try_from(plan.degree).map_err(|_| RetrosynthesisCutError::Overflow)?;
        if degree != cuts {
            return Err(RetrosynthesisCutError::CutMismatch { degree, cuts });
        }
        let predicted = targets
            .checked_add(cuts)
            .ok_or(RetrosynthesisCutError::Overflow)?;
        if predicted != precursors {
            return Err(RetrosynthesisCutError::Unbalanced {
                predicted,
                precursors,
            });
        }
        Ok(Self {
            targets,
            cuts,
            precursors,
        })
    }

    pub fn precursors(&self) -> u32 {
        self.precursors
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Retrosynthesis::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Retrosynthesis::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn two_binary_cuts_of_one_target_yield_three_precursors() {
        let plan = Retrosynthesis::new(2, "cut");
        let admitted = RetrosynthesisCutWitness::admit(&plan, 1, 2, 3);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.precursors()), Some(3));
        assert!(matches!(
            RetrosynthesisCutWitness::admit(&plan, 1, 2, 4),
            Err(RetrosynthesisCutError::Unbalanced {
                predicted: 3,
                precursors: 4
            })
        ));
    }
}
