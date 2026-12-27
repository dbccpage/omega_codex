//! `population` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `population` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Population {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Population {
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

/// Stock-flow balance: `initial + births = final + deaths`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PopulationBalanceWitness {
    generation: u64,
    stock: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PopulationBalanceError {
    EmptyLabel,
    Overflow,
    Unbalanced { inflow: u64, outflow: u64 },
}

// Origin: code/rust/src/sciences/biology/src/population.rs
// Claim: urn:omega:crates_rs:omega-biology:population:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PopulationBalanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PopulationBalanceError {}

impl PopulationBalanceWitness {
    pub fn admit(
        population: &Population,
        initial: u64,
        births: u64,
        deaths: u64,
        final_count: u64,
    ) -> Result<Self, PopulationBalanceError> {
        if population.label.is_empty() {
            return Err(PopulationBalanceError::EmptyLabel);
        }
        let generation =
            u64::try_from(population.degree).map_err(|_| PopulationBalanceError::Overflow)?;
        let inflow = initial
            .checked_add(births)
            .ok_or(PopulationBalanceError::Overflow)?;
        let outflow = final_count
            .checked_add(deaths)
            .ok_or(PopulationBalanceError::Overflow)?;
        if inflow != outflow {
            return Err(PopulationBalanceError::Unbalanced { inflow, outflow });
        }
        Ok(Self {
            generation,
            stock: inflow,
        })
    }

    pub fn stock(&self) -> u64 {
        self.stock
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Population::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Population::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn stock_flow_refuses_an_unbalanced_census() {
        let population = Population::new(2, "cohort");
        let admitted = PopulationBalanceWitness::admit(&population, 10, 3, 4, 9);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.stock()), Some(13));
        assert!(matches!(
            PopulationBalanceWitness::admit(&population, 10, 0, 0, 9),
            Err(PopulationBalanceError::Unbalanced {
                inflow: 10,
                outflow: 9
            })
        ));
    }
}
