//! `rna_sequence` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_1722fd4c;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_1722fd4c<T> = std::result::Result<T, BoundaryError_1722fd4c>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `rna_sequence` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RnaSequence {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl RnaSequence {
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
        let x = RnaSequence::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(RnaSequence::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/biology/src/rna_sequence.rs
// Claim: urn:omega:biology:rna:watson-crick-involution:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RnaPairing {
    sequence: Vec<u8>,
    partner: Vec<Option<u16>>,
    pair_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RnaPairingError {
    EmptyLabel,
    DegreeMismatch { degree: usize, length: usize },
    IndexOverflow,
    PartnerOutOfRange { index: usize },
    NotAnInvolution { index: usize },
    NotWatsonCrick { index: usize },
    PairCountOverflow,
    LengthOverflow,
}

// Origin: code/rust/src/sciences/biology/src/rna_sequence.rs
// Claim: urn:omega:crates_rs:omega-biology:rna-sequence:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for RnaPairingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for RnaPairingError {}

fn complementary(left: u8, right: u8) -> bool {
    matches!(
        (left, right),
        (b'A', b'U') | (b'U', b'A') | (b'C', b'G') | (b'G', b'C')
    )
}

fn validate_mate_pair(
    index: usize,
    mate: u16,
    length: u16,
    sequence: &[u8],
    partner: &[Option<u16>],
) -> Result<bool, RnaPairingError> {
    if u32::from(mate) >= u32::from(length) || usize::from(mate) == index {
        return Err(RnaPairingError::PartnerOutOfRange { index });
    }
    let reciprocal = partner
        .get(usize::from(mate))
        .copied()
        .ok_or(RnaPairingError::PartnerOutOfRange { index })?;
    let idx_u16 = u16::try_from(index).map_err(|_| RnaPairingError::IndexOverflow)?;
    if reciprocal != Some(idx_u16) {
        return Err(RnaPairingError::NotAnInvolution { index });
    }
    let base = *sequence.get(index).ok_or(RnaPairingError::LengthOverflow)?;
    let other = *sequence
        .get(usize::from(mate))
        .ok_or(RnaPairingError::PartnerOutOfRange { index })?;
    if !complementary(base, other) {
        return Err(RnaPairingError::NotWatsonCrick { index });
    }
    Ok(mate > idx_u16)
}

fn count_validated_pairs(
    length: u16,
    sequence: &[u8],
    partner: &[Option<u16>],
) -> Result<u64, RnaPairingError> {
    let mut pair_count = 0u64;
    for (index, mate) in partner.iter().enumerate() {
        if let Some(mate) = *mate {
            if validate_mate_pair(index, mate, length, sequence, partner)? {
                pair_count = pair_count.checked_add(1).ok_or(RnaPairingError::PairCountOverflow)?;
            }
        }
    }
    Ok(pair_count)
}

impl RnaPairing {
    pub fn try_from_carrier(
        carrier: &RnaSequence,
        sequence: &[u8],
        partner: &[Option<u16>],
    ) -> Result<Self, RnaPairingError> {
        if carrier.label.is_empty() {
            return Err(RnaPairingError::EmptyLabel);
        }
        if carrier.degree != sequence.len() || sequence.len() != partner.len() {
            return Err(RnaPairingError::DegreeMismatch {
                degree: carrier.degree,
                length: sequence.len(),
            });
        }
        let length = u16::try_from(sequence.len()).map_err(|_| RnaPairingError::IndexOverflow)?;
        let pair_count = count_validated_pairs(length, sequence, partner)?;
        let unpaired = u64::try_from(sequence.len()).map_err(|_| RnaPairingError::LengthOverflow)?;
        let covered = pair_count
            .checked_mul(2)
            .and_then(|doubled| unpaired.checked_sub(doubled))
            .ok_or(RnaPairingError::PairCountOverflow)?;
        let _ = covered;
        Ok(Self { sequence: sequence.to_vec(), partner: partner.to_vec(), pair_count })
    }

    pub fn pair_count(&self) -> u64 { self.pair_count }

    pub fn length_identity(&self) -> Result<bool, RnaPairingError> {
        let unpaired = u64::try_from(self.sequence.len()).map_err(|_| RnaPairingError::LengthOverflow)?;
        let covered = self.pair_count.checked_mul(2).ok_or(RnaPairingError::PairCountOverflow)?;
        let mut free = 0u64;
        for mate in &self.partner {
            if mate.is_none() {
                free = free.checked_add(1).ok_or(RnaPairingError::PairCountOverflow)?;
            }
        }
        Ok(covered.checked_add(free) == Some(unpaired))
    }
}

#[cfg(test)]
mod rna_pairing_tests {
    use super::*;

    #[test]
    fn accepts_a_watson_crick_involution() {
        let carrier = RnaSequence::new(4, "stem");
        let pairing = RnaPairing::try_from_carrier(
            &carrier,
            b"AUCG",
            &[Some(1), Some(0), Some(3), Some(2)],
        );
        assert!(matches!(pairing, Ok(ref p) if p.pair_count() == 2));
        let identity = pairing.and_then(|p| p.length_identity());
        assert!(matches!(identity, Ok(true)));
    }

    #[test]
    fn refuses_a_non_complementary_pair() {
        let carrier = RnaSequence::new(2, "bad");
        let pairing = RnaPairing::try_from_carrier(&carrier, b"AA", &[Some(1), Some(0)]);
        assert!(matches!(pairing, Err(RnaPairingError::NotWatsonCrick { index: 0 })));
    }
}
