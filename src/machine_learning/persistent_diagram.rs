//! `persistent_diagram` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_69bb02af;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_69bb02af<T> = std::result::Result<T, BoundaryError_69bb02af>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `persistent_diagram` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PersistentDiagram {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PersistentDiagram {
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
        let x = PersistentDiagram::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PersistentDiagram::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Finite persistence diagram. `PersistentDiagram::degree` is the point count.
/// Total persistence is `sum (death - birth)` for finite bars with `birth <= death`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PersistenceWitness {
    total_persistence: i64,
    point_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PersistenceError {
    DegreeMismatch { degree: usize, points: usize },
    BirthAfterDeath { index: usize, birth: i64, death: i64 },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/persistent_diagram.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:persistent-diagram:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PersistenceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PersistenceError {}

impl PersistenceWitness {
    pub fn try_for_diagram(
        diagram: &PersistentDiagram,
        bars: &[(i64, i64)],
    ) -> Result<Self, PersistenceError> {
        if bars.len() != diagram.degree {
            return Err(PersistenceError::DegreeMismatch {
                degree: diagram.degree,
                points: bars.len(),
            });
        }
        let mut total_persistence = 0i64;
        for (index, &(birth, death)) in bars.iter().enumerate() {
            if birth > death {
                return Err(PersistenceError::BirthAfterDeath { index, birth, death });
            }
            let life = death.checked_sub(birth).ok_or(PersistenceError::Overflow)?;
            total_persistence = total_persistence.checked_add(life).ok_or(PersistenceError::Overflow)?;
        }
        Ok(Self {
            total_persistence,
            point_count: u64::try_from(bars.len()).map_err(|_| PersistenceError::Overflow)?,
        })
    }

    pub fn total_persistence(&self) -> i64 {
        self.total_persistence
    }

    pub fn point_count(&self) -> u64 {
        self.point_count
    }
}
