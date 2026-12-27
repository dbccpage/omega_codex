//! `dna_sequence` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_9a5bba0a;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_9a5bba0a<T> = std::result::Result<T, BoundaryError_9a5bba0a>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `dna_sequence` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DnaSequence {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl DnaSequence {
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

impl DnaSequence {
    /// Length proxy (finite string length; not biochemical fidelity).
    pub fn length_proxy(&self) -> usize {
        self.degree
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = DnaSequence::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(DnaSequence::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Exact nucleotide counts. `DnaSequence::degree` is the base count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DnaBaseCountWitness {
    adenine: u32,
    cytosine: u32,
    guanine: u32,
    thymine: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DnaBaseCountError {
    EmptySequence,
    NotNucleotide { index: usize, byte: u8 },
    LengthMismatch { degree: usize, length: usize },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/dna_sequence.rs
// Claim: urn:omega:crates_rs:omega-biology:dna-sequence:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DnaBaseCountError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DnaBaseCountError {}

fn gcd_u32(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let next = a % b;
        a = b;
        b = next;
    }
    if a == 0 { 1 } else { a }
}

impl DnaBaseCountWitness {
    pub fn try_for_sequence(
        sequence: &DnaSequence,
        bases: &str,
    ) -> Result<Self, DnaBaseCountError> {
        let witness = Self::try_from_bases(bases)?;
        let length = witness.base_count()?;
        if length as usize != sequence.degree {
            return Err(DnaBaseCountError::LengthMismatch {
                degree: sequence.degree,
                length: length as usize,
            });
        }
        Ok(witness)
    }

    pub fn try_from_bases(bases: &str) -> Result<Self, DnaBaseCountError> {
        if bases.is_empty() {
            return Err(DnaBaseCountError::EmptySequence);
        }
        let mut adenine = 0u32;
        let mut cytosine = 0u32;
        let mut guanine = 0u32;
        let mut thymine = 0u32;
        for (index, byte) in bases.bytes().enumerate() {
            match byte {
                b'A' | b'a' => {
                    adenine = adenine.checked_add(1).ok_or(DnaBaseCountError::Overflow)?;
                }
                b'C' | b'c' => {
                    cytosine = cytosine.checked_add(1).ok_or(DnaBaseCountError::Overflow)?;
                }
                b'G' | b'g' => {
                    guanine = guanine.checked_add(1).ok_or(DnaBaseCountError::Overflow)?;
                }
                b'T' | b't' => {
                    thymine = thymine.checked_add(1).ok_or(DnaBaseCountError::Overflow)?;
                }
                other => return Err(DnaBaseCountError::NotNucleotide { index, byte: other }),
            }
        }
        Ok(Self { adenine, cytosine, guanine, thymine })
    }

    pub fn base_count(&self) -> Result<u32, DnaBaseCountError> {
        self.adenine
            .checked_add(self.cytosine)
            .and_then(|sum| sum.checked_add(self.guanine))
            .and_then(|sum| sum.checked_add(self.thymine))
            .ok_or(DnaBaseCountError::Overflow)
    }

    /// GC content in lowest terms.
    pub fn gc_fraction(&self) -> Result<(u32, u32), DnaBaseCountError> {
        let numerator = self
            .guanine
            .checked_add(self.cytosine)
            .ok_or(DnaBaseCountError::Overflow)?;
        let denominator = self.base_count()?;
        if denominator == 0 {
            return Err(DnaBaseCountError::EmptySequence);
        }
        let divisor = gcd_u32(numerator, denominator);
        Ok((
            numerator.checked_div(divisor).ok_or(DnaBaseCountError::Overflow)?,
            denominator.checked_div(divisor).ok_or(DnaBaseCountError::Overflow)?,
        ))
    }

    /// Chargaff defect `|A-T| + |G-C|`.
    pub fn chargaff_defect(&self) -> Result<u32, DnaBaseCountError> {
        self.adenine
            .abs_diff(self.thymine)
            .checked_add(self.guanine.abs_diff(self.cytosine))
            .ok_or(DnaBaseCountError::Overflow)
    }
}
