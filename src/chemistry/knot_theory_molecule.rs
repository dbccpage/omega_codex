//! `knot_theory_molecule` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_44c7ae7e;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_44c7ae7e<T> = std::result::Result<T, BoundaryError_44c7ae7e>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `knot_theory_molecule` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct KnotTheoryMolecule {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl KnotTheoryMolecule {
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

// Origin: code/rust/src/sciences/chemistry/src/knot_theory_molecule.rs
// Claim: urn:omega:crates_rs:omega-chemistry:knot-theory-molecule:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = KnotTheoryMolecule::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(KnotTheoryMolecule::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Double-occurrence Gauss word with a single sign per crossing.
///
/// Writhe and crossing number have the same parity because `c - w = 2 n_-`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SignedGaussWord {
    crossings: usize,
    writhe: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GaussError {
    Empty,
    Occurrence,
    Sign,
    Parity,
    Overflow,
}

impl std::fmt::Display for GaussError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => write!(f, "Gauss word is empty"),
            Self::Occurrence => write!(f, "each crossing label must occur exactly twice"),
            Self::Sign => write!(f, "a crossing's two visits disagree in sign"),
            Self::Parity => write!(f, "crossing number and writhe have opposite parity"),
            Self::Overflow => write!(f, "writhe overflow"),
        }
    }
}

impl std::error::Error for GaussError {}

fn record_crossing_label(seen: &mut Vec<(u16, i8, u8)>, label: u16, sign: i8) -> Result<(), GaussError> {
    if sign != 1 && sign != -1 {
        return Err(GaussError::Sign);
    }
    if let Some(slot) = seen.iter_mut().find(|item| item.0 == label) {
        if slot.1 != sign {
            return Err(GaussError::Sign);
        }
        slot.2 = slot.2.checked_add(1).ok_or(GaussError::Overflow)?;
    } else {
        seen.push((label, sign, 1));
    }
    Ok(())
}

fn collect_gauss_crossings(word: &[(u16, i8)]) -> Result<Vec<(u16, i8, u8)>, GaussError> {
    if word.is_empty() || word.len() > 64 {
        return Err(GaussError::Empty);
    }
    let mut seen: Vec<(u16, i8, u8)> = Vec::new();
    for &(label, sign) in word {
        record_crossing_label(&mut seen, label, sign)?;
    }
    if seen.iter().any(|item| item.2 != 2) {
        return Err(GaussError::Occurrence);
    }
    Ok(seen)
}

impl SignedGaussWord {
    pub fn certify(word: &[(u16, i8)]) -> Result<Self, GaussError> {
        let seen = collect_gauss_crossings(word)?;
        let mut writhe = 0i64;
        for &(_, sign, _) in &seen {
            writhe = writhe.checked_add(i64::from(sign)).ok_or(GaussError::Overflow)?;
        }
        let crossings = seen.len();
        let count = i64::try_from(crossings).map_err(|_| GaussError::Overflow)?;
        if (count - writhe) % 2 != 0 {
            return Err(GaussError::Parity);
        }
        Ok(Self { crossings, writhe })
    }

    pub fn crossings(&self) -> usize {
        self.crossings
    }

    pub fn writhe(&self) -> i64 {
        self.writhe
    }
}

#[cfg(test)]
mod exact_gauss_tests {
    use super::*;

    #[test]
    fn two_crossings_of_opposite_sign_have_writhe_zero() {
        let word = SignedGaussWord::certify(&[(1, 1), (2, -1), (1, 1), (2, -1)]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(word.crossings(), 2);
        assert_eq!(word.writhe(), 0);
    }

    #[test]
    fn a_single_visit_is_refused() {
        assert_eq!(
            SignedGaussWord::certify(&[(1, 1)]),
            Err(GaussError::Occurrence)
        );
    }
}
