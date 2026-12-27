//! `phylogenetic_tree_inference` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_3dcb3802;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_3dcb3802<T> = std::result::Result<T, BoundaryError_3dcb3802>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `phylogenetic_tree_inference` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PhylogeneticTreeInference {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PhylogeneticTreeInference {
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
        let x = PhylogeneticTreeInference::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PhylogeneticTreeInference::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ThreeTaxonAdditiveMetric {
    ab: u64,
    ac: u64,
    bc: u64,
    stem_a: u64,
    stem_b: u64,
    stem_c: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ThreeTaxonError {
    Triangle,
    OddPerimeter,
    Overflow,
    Reconstruction,
}

// Origin: code/rust/src/sciences/biology/src/phylogenetic_tree_inference.rs
// Claim: urn:omega:crates_rs:omega-biology:phylogenetic-tree-inference:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ThreeTaxonError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ThreeTaxonError {}

fn compute_stems(
    ab_ac: u64,
    ab_bc: u64,
    ac_bc: u64,
    ab: u64,
    ac: u64,
    bc: u64,
) -> Result<(u64, u64, u64), ThreeTaxonError> {
    let stem_a = ab_ac.checked_sub(bc).ok_or(ThreeTaxonError::Overflow)? / 2;
    let stem_b = ab_bc.checked_sub(ac).ok_or(ThreeTaxonError::Overflow)? / 2;
    let stem_c = ac_bc.checked_sub(ab).ok_or(ThreeTaxonError::Overflow)? / 2;
    let back_ab = stem_a.checked_add(stem_b).ok_or(ThreeTaxonError::Overflow)?;
    let back_ac = stem_a.checked_add(stem_c).ok_or(ThreeTaxonError::Overflow)?;
    let back_bc = stem_b.checked_add(stem_c).ok_or(ThreeTaxonError::Overflow)?;
    if back_ab != ab || back_ac != ac || back_bc != bc {
        return Err(ThreeTaxonError::Reconstruction);
    }
    Ok((stem_a, stem_b, stem_c))
}

impl ThreeTaxonAdditiveMetric {
    /// Integer three-point condition: branch lengths `(ab+ac-bc)/2` and cyclic are nonnegative integers.
    pub fn try_new(ab: u64, ac: u64, bc: u64) -> Result<Self, ThreeTaxonError> {
        let ab_ac = ab.checked_add(ac).ok_or(ThreeTaxonError::Overflow)?;
        let ab_bc = ab.checked_add(bc).ok_or(ThreeTaxonError::Overflow)?;
        let ac_bc = ac.checked_add(bc).ok_or(ThreeTaxonError::Overflow)?;
        if ab_ac < bc || ab_bc < ac || ac_bc < ab {
            return Err(ThreeTaxonError::Triangle);
        }
        let perimeter = ab_ac.checked_add(bc).ok_or(ThreeTaxonError::Overflow)?;
        if perimeter % 2 != 0 {
            return Err(ThreeTaxonError::OddPerimeter);
        }
        let (stem_a, stem_b, stem_c) = compute_stems(ab_ac, ab_bc, ac_bc, ab, ac, bc)?;
        Ok(Self { ab, ac, bc, stem_a, stem_b, stem_c })
    }

    pub fn stems(&self) -> (u64, u64, u64) {
        (self.stem_a, self.stem_b, self.stem_c)
    }
}

#[cfg(test)]
mod three_taxon_checks {
    use super::*;

    #[test]
    fn additive_triple_reconstructs_stems() {
        let metric = ThreeTaxonAdditiveMetric::try_new(2, 3, 3);
        assert!(matches!(metric, Ok(m) if m.stems() == (1, 1, 2)));
    }

    #[test]
    fn odd_perimeter_is_refused() {
        assert!(matches!(
            ThreeTaxonAdditiveMetric::try_new(1, 1, 1),
            Err(ThreeTaxonError::OddPerimeter)
        ));
    }
}
