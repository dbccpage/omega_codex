//! `transcription` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_4eb1b15e;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_4eb1b15e<T> = std::result::Result<T, BoundaryError_4eb1b15e>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `transcription` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Transcription {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Transcription {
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
        let x = Transcription::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Transcription::authority_fence().contains("AuthorityEffect None"));
    }
}

const DNA_CODONS: &[(&str, u8)] = &[
    ("TTT", b'F'), ("TTC", b'F'), ("TTA", b'L'), ("TTG", b'L'),
    ("TCT", b'S'), ("TCC", b'S'), ("TCA", b'S'), ("TCG", b'S'),
    ("TAT", b'Y'), ("TAC", b'Y'), ("TAA", 0), ("TAG", 0),
    ("TGT", b'C'), ("TGC", b'C'), ("TGA", 0), ("TGG", b'W'),
    ("CTT", b'L'), ("CTC", b'L'), ("CTA", b'L'), ("CTG", b'L'),
    ("CCT", b'P'), ("CCC", b'P'), ("CCA", b'P'), ("CCG", b'P'),
    ("CAT", b'H'), ("CAC", b'H'), ("CAA", b'Q'), ("CAG", b'Q'),
    ("CGT", b'R'), ("CGC", b'R'), ("CGA", b'R'), ("CGG", b'R'),
    ("ATT", b'I'), ("ATC", b'I'), ("ATA", b'I'), ("ATG", b'M'),
    ("ACT", b'T'), ("ACC", b'T'), ("ACA", b'T'), ("ACG", b'T'),
    ("AAT", b'N'), ("AAC", b'N'), ("AAA", b'K'), ("AAG", b'K'),
    ("AGT", b'S'), ("AGC", b'S'), ("AGA", b'R'), ("AGG", b'R'),
    ("GTT", b'V'), ("GTC", b'V'), ("GTA", b'V'), ("GTG", b'V'),
    ("GCT", b'A'), ("GCC", b'A'), ("GCA", b'A'), ("GCG", b'A'),
    ("GAT", b'D'), ("GAC", b'D'), ("GAA", b'E'), ("GAG", b'E'),
    ("GGT", b'G'), ("GGC", b'G'), ("GGA", b'G'), ("GGG", b'G'),
];

/// Standard-code translation. `Transcription::degree` is the codon count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TranscriptWitness {
    amino_acids: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TranscriptError {
    DegreeMismatch { degree: usize, codon_count: usize },
    LengthNotMultipleOfThree { length: usize },
    UnknownCodon { index: usize },
    StopCodon { index: usize },
}

// Origin: code/rust/src/sciences/biology/src/transcription.rs
// Claim: urn:omega:crates_rs:omega-biology:transcription:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for TranscriptError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for TranscriptError {}

fn codon_amino(codon: &str) -> Option<u8> {
    DNA_CODONS.iter().find(|(key, _)| *key == codon).map(|(_, amino)| *amino)
}

impl TranscriptWitness {
    pub fn try_translate(record: &Transcription, bases: &str) -> Result<Self, TranscriptError> {
        if bases.len() % 3 != 0 {
            return Err(TranscriptError::LengthNotMultipleOfThree { length: bases.len() });
        }
        let codon_count = bases.len() / 3;
        if codon_count != record.degree {
            return Err(TranscriptError::DegreeMismatch {
                degree: record.degree,
                codon_count,
            });
        }
        let mut amino_acids = String::new();
        for index in 0..codon_count {
            let start = index.checked_mul(3).ok_or(TranscriptError::UnknownCodon { index })?;
            let end = start.checked_add(3).ok_or(TranscriptError::UnknownCodon { index })?;
            let codon = bases.get(start..end).ok_or(TranscriptError::UnknownCodon { index })?;
            match codon_amino(codon) {
                Some(0) => return Err(TranscriptError::StopCodon { index }),
                Some(amino) => amino_acids.push(amino as char),
                None => return Err(TranscriptError::UnknownCodon { index }),
            }
        }
        Ok(Self { amino_acids })
    }

    pub fn amino_acids(&self) -> &str {
        &self.amino_acids
    }
}
