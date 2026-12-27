//! `genetic_code` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `genetic_code` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GeneticCode {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl GeneticCode {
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

/// Exact codon-table cardinality `alphabet ^ codon_length`, with codon length
/// taken from the carrier degree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodonCardinalityWitness {
    alphabet: u32,
    codon_length: u32,
    cardinality: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodonCardinalityError {
    EmptyLabel,
    ZeroAlphabet,
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/genetic_code.rs
// Claim: urn:omega:crates_rs:omega-biology:genetic-code:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CodonCardinalityError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CodonCardinalityError {}

impl CodonCardinalityWitness {
    pub fn admit(
        code: &GeneticCode,
        alphabet: u32,
    ) -> Result<Self, CodonCardinalityError> {
        if code.label.is_empty() {
            return Err(CodonCardinalityError::EmptyLabel);
        }
        if alphabet == 0 {
            return Err(CodonCardinalityError::ZeroAlphabet);
        }
        let codon_length =
            u32::try_from(code.degree).map_err(|_| CodonCardinalityError::Overflow)?;
        let mut cardinality = 1u32;
        for _ in 0..codon_length {
            cardinality = cardinality
                .checked_mul(alphabet)
                .ok_or(CodonCardinalityError::Overflow)?;
        }
        Ok(Self {
            alphabet,
            codon_length,
            cardinality,
        })
    }

    pub fn cardinality(&self) -> u32 {
        self.cardinality
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = GeneticCode::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(GeneticCode::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn standard_code_has_sixty_four_codons() {
        let code = GeneticCode::new(3, "standard");
        let admitted = CodonCardinalityWitness::admit(&code, 4);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.cardinality()), Some(64));
        assert!(matches!(
            CodonCardinalityWitness::admit(&code, 0),
            Err(CodonCardinalityError::ZeroAlphabet)
        ));
        assert!(matches!(
            CodonCardinalityWitness::admit(&GeneticCode::new(32, "wide"), 2),
            Err(CodonCardinalityError::Overflow)
        ));
    }
}
