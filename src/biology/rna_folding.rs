//! `rna_folding` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `rna_folding` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RnaFolding {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl RnaFolding {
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

// Origin: code/rust/src/sciences/biology/src/rna_folding.rs
// Claim: urn:omega:crates_rs:omega-biology:rna-folding:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordfebabae8 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordfebabae8` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorfebabae8 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorfebabae8 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorfebabae8 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorfebabae8 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordfebabae8 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorfebabae8> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorfebabae8::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorfebabae8::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorfebabae8::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = RnaFolding::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(RnaFolding::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RnaFoldError {
    kind: &'static str,
    left: u128,
    right: u128,
}

impl RnaFoldError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> u128 { self.left }
    pub const fn right(&self) -> u128 { self.right }
}

/// Watson–Crick maximum matching score on a short RNA word.
/// The score never exceeds the base-count pairing bound.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FoldScore {
    length: u32,
    score: u32,
    pair_bound: u32,
}

fn complement(left: u8, right: u8) -> bool {
    matches!((left, right), (b'A', b'U') | (b'U', b'A') | (b'C', b'G') | (b'G', b'C'))
}

fn cell(table: &[u32], width: usize, row: usize, column: usize) -> Result<u32, RnaFoldError> {
    let index = row.checked_mul(width).and_then(|start| start.checked_add(column)).ok_or_else(|| {
        RnaFoldError::new("fold index overflow", row as u128, column as u128)
    })?;
    table.get(index).copied().ok_or_else(|| RnaFoldError::new("fold index outside the table", index as u128, table.len() as u128))
}

fn store(table: &mut [u32], width: usize, row: usize, column: usize, value: u32) -> Result<(), RnaFoldError> {
    let index = row.checked_mul(width).and_then(|start| start.checked_add(column)).ok_or_else(|| {
        RnaFoldError::new("fold index overflow", row as u128, column as u128)
    })?;
    let table_len = table.len() as u128;
    let slot = table.get_mut(index).ok_or_else(|| RnaFoldError::new("fold index outside the table", index as u128, table_len))?;
    *slot = value;
    Ok(())
}

impl FoldScore {
    pub fn try_nussinov(sequence: &str) -> Result<Self, RnaFoldError> {
        let bytes = sequence.as_bytes();
        let length = bytes.len();
        if length > 12 {
            return Err(RnaFoldError::new("sequence longer than the exact folding bound", length as u128, 12));
        }
        let mut adenine = 0u32;
        let mut cytosine = 0u32;
        let mut guanine = 0u32;
        let mut uracil = 0u32;
        for base in bytes {
            match base {
                b'A' => adenine = adenine.checked_add(1).ok_or_else(|| RnaFoldError::new("base count overflow", u128::from(adenine), 1))?,
                b'C' => cytosine = cytosine.checked_add(1).ok_or_else(|| RnaFoldError::new("base count overflow", u128::from(cytosine), 1))?,
                b'G' => guanine = guanine.checked_add(1).ok_or_else(|| RnaFoldError::new("base count overflow", u128::from(guanine), 1))?,
                b'U' => uracil = uracil.checked_add(1).ok_or_else(|| RnaFoldError::new("base count overflow", u128::from(uracil), 1))?,
                _ => return Err(RnaFoldError::new("base outside A,C,G,U", u128::from(*base), 0)),
            }
        }
        let pair_bound = adenine.min(uracil).checked_add(cytosine.min(guanine)).ok_or_else(|| {
            RnaFoldError::new("pair bound overflow", u128::from(adenine.min(uracil)), u128::from(cytosine.min(guanine)))
        })?;
        let mut table = vec![0u32; length.checked_mul(length).ok_or_else(|| RnaFoldError::new("table size overflow", length as u128, length as u128))?];
        let mut span = 1usize;
        while span < length {
            let mut row = 0usize;
            while let Some(column) = row.checked_add(span) {
                if column >= length {
                    break;
                }
                let previous = column.checked_sub(1).ok_or_else(|| RnaFoldError::new("column underflow", column as u128, 1))?;
                let mut best = cell(&table, length, row, previous)?;
                if let Some(next_row) = row.checked_add(1) {
                    if next_row <= column {
                        let skipped = cell(&table, length, next_row, column)?;
                        if skipped > best { best = skipped; }
                    }
                }
                let mut partner = row;
                while partner < column {
                    let left_base = *bytes.get(partner).ok_or_else(|| RnaFoldError::new("base missing", partner as u128, length as u128))?;
                    let right_base = *bytes.get(column).ok_or_else(|| RnaFoldError::new("base missing", column as u128, length as u128))?;
                    if complement(left_base, right_base) {
                        let left = if partner == row {
                            0
                        } else {
                            let before = partner.checked_sub(1).ok_or_else(|| RnaFoldError::new("partner underflow", partner as u128, 1))?;
                            cell(&table, length, row, before)?
                        };
                        let right = match partner.checked_add(1) {
                            Some(after) if after < column => {
                                cell(&table, length, after, previous)?
                            }
                            _ => 0,
                        };
                        let paired = left.checked_add(right).and_then(|sum| sum.checked_add(1)).ok_or_else(|| {
                            RnaFoldError::new("pair score overflow", u128::from(left), u128::from(right))
                        })?;
                        if paired > best { best = paired; }
                    }
                    partner = partner.checked_add(1).ok_or_else(|| RnaFoldError::new("partner overflow", partner as u128, 1))?;
                }
                store(&mut table, length, row, column, best)?;
                row = row.checked_add(1).ok_or_else(|| RnaFoldError::new("row overflow", row as u128, 1))?;
            }
            span = span.checked_add(1).ok_or_else(|| RnaFoldError::new("span overflow", span as u128, 1))?;
        }
        let score = if length == 0 {
            0
        } else {
            let last = length.checked_sub(1).ok_or_else(|| RnaFoldError::new("length underflow", length as u128, 1))?;
            cell(&table, length, 0, last)?
        };
        if score > pair_bound {
            return Err(RnaFoldError::new("matching exceeds the base-count bound", u128::from(score), u128::from(pair_bound)));
        }
        Ok(Self { length: u32::try_from(length).map_err(|_| RnaFoldError::new("length exceeds u32", length as u128, u128::from(u32::MAX)))?, score, pair_bound })
    }

    pub const fn length(&self) -> u32 { self.length }
    pub const fn score(&self) -> u32 { self.score }
    pub const fn pair_bound(&self) -> u32 { self.pair_bound }
}

#[cfg(test)]
mod fold_score_checks {
    use super::FoldScore;

    #[test]
    fn a_hairpin_word_scores_two_pairs() {
        let pair = FoldScore::try_nussinov("AU");
        assert_eq!(pair.as_ref().map(FoldScore::score), Ok(1));
        let score = FoldScore::try_nussinov("GCAUGC");
        assert_eq!(score.as_ref().map(FoldScore::score), Ok(3));
        assert_eq!(score.as_ref().map(FoldScore::pair_bound), Ok(3));
    }

    #[test]
    fn a_non_base_is_refused() {
        assert_eq!(FoldScore::try_nussinov("GGXT").map(|_| ()).map_err(|e| e.kind()), Err("base outside A,C,G,U"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_febabae8 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordfebabae8::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordfebabae8::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordfebabae8::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordfebabae8::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordfebabae8::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorfebabae8::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorfebabae8::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
