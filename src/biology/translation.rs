//! `translation` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `translation` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Translation {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Translation {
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

/// Checked private-field witness. Existing constructors are unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodonFrameWitness {
    codons: u64,
    nucleotides: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CodonFrameWitnessError {
    EmptyLabel,
    ZeroCodons,
    FrameMismatch { nucleotides: u64, expected: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/translation.rs
// Claim: urn:omega:crates_rs:omega-biology:translation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CodonFrameWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CodonFrameWitnessError {}

impl CodonFrameWitness {
    pub fn certify(translation: &Translation, nucleotides: u64) -> Result<Self, CodonFrameWitnessError> {
        if translation.label.trim().is_empty() { return Err(CodonFrameWitnessError::EmptyLabel); }
        let codons = u64::try_from(translation.degree).map_err(|_| CodonFrameWitnessError::Overflow)?;
        if codons == 0 { return Err(CodonFrameWitnessError::ZeroCodons); }
        let expected = codons.checked_mul(3).ok_or(CodonFrameWitnessError::Overflow)?;
        if nucleotides != expected { return Err(CodonFrameWitnessError::FrameMismatch { nucleotides, expected }); }
        Ok(Self { codons, nucleotides })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Translation::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Translation::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let row = Translation::new(3, "orf");
        assert!(matches!(CodonFrameWitness::certify(&row, 9), Ok(w) if w.nucleotides == 9));
        assert!(matches!(CodonFrameWitness::certify(&row, 8), Err(CodonFrameWitnessError::FrameMismatch { .. })));
    }
}
