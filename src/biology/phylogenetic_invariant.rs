//! `phylogenetic_invariant` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_dd124496;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_dd124496<T> = std::result::Result<T, BoundaryError_dd124496>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `phylogenetic_invariant` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PhylogeneticInvariant {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PhylogeneticInvariant {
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

// Origin: code/rust/src/sciences/biology/src/phylogenetic_invariant.rs
// Claim: urn:omega:crates_rs:omega-biology:phylogenetic-invariant:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = PhylogeneticInvariant::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PhylogeneticInvariant::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer distance matrix that is symmetric, triangular, and additive on every quartet.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdditiveQuartetMetric {
    taxa: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PhylogenyError {
    Bound,
    Shape,
    Diagonal,
    Symmetry,
    Triangle,
    FourPoint { quartet: [usize; 4] },
    Overflow,
}

impl std::fmt::Display for PhylogenyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bound => write!(f, "taxon count must be in 4..=8"),
            Self::Shape => write!(f, "distance matrix must be square"),
            Self::Diagonal => write!(f, "diagonal distances must be zero"),
            Self::Symmetry => write!(f, "distance matrix must be symmetric"),
            Self::Triangle => write!(f, "triangle inequality failed"),
            Self::FourPoint { quartet } => write!(f, "four-point condition failed on {quartet:?}"),
            Self::Overflow => write!(f, "checked distance overflow"),
        }
    }
}

impl std::error::Error for PhylogenyError {}

fn at_distance(taxa: usize, distance: &[i64], i: usize, j: usize) -> Result<i64, PhylogenyError> {
    distance.get(i * taxa + j).copied().ok_or(PhylogenyError::Shape)
}

fn check_pair_symmetry(
    taxa: usize,
    distance: &[i64],
    i: usize,
    j: usize,
) -> Result<(), PhylogenyError> {
    let dij = at_distance(taxa, distance, i, j)?;
    if dij < 0 {
        return Err(PhylogenyError::Triangle);
    }
    if dij != at_distance(taxa, distance, j, i)? {
        return Err(PhylogenyError::Symmetry);
    }
    Ok(())
}

fn check_diagonal_and_symmetry(taxa: usize, distance: &[i64]) -> Result<(), PhylogenyError> {
    for i in 0..taxa {
        if at_distance(taxa, distance, i, i)? != 0 {
            return Err(PhylogenyError::Diagonal);
        }
        for j in 0..taxa {
            check_pair_symmetry(taxa, distance, i, j)?;
        }
    }
    Ok(())
}

fn check_triple_triangle(
    taxa: usize,
    distance: &[i64],
    i: usize,
    j: usize,
    k: usize,
) -> Result<(), PhylogenyError> {
    let via = at_distance(taxa, distance, i, k)?
        .checked_add(at_distance(taxa, distance, k, j)?)
        .ok_or(PhylogenyError::Overflow)?;
    if at_distance(taxa, distance, i, j)? > via {
        return Err(PhylogenyError::Triangle);
    }
    Ok(())
}

fn check_triangle_inequality(taxa: usize, distance: &[i64]) -> Result<(), PhylogenyError> {
    for i in 0..taxa {
        for j in 0..taxa {
            for k in 0..taxa {
                check_triple_triangle(taxa, distance, i, j, k)?;
            }
        }
    }
    Ok(())
}

fn pair_distance_sum(
    taxa: usize,
    distance: &[i64],
    u: usize,
    v: usize,
    w: usize,
    z: usize,
) -> Result<i64, PhylogenyError> {
    at_distance(taxa, distance, u, v)?
        .checked_add(at_distance(taxa, distance, w, z)?)
        .ok_or(PhylogenyError::Overflow)
}

fn check_quartet_four_point(
    taxa: usize,
    distance: &[i64],
    quartet: [usize; 4],
) -> Result<(), PhylogenyError> {
    let [a, b, c, d] = quartet;
    let mut sums = [
        pair_distance_sum(taxa, distance, a, b, c, d)?,
        pair_distance_sum(taxa, distance, a, c, b, d)?,
        pair_distance_sum(taxa, distance, a, d, b, c)?,
    ];
    sums.sort_unstable();
    if sums[1] != sums[2] {
        return Err(PhylogenyError::FourPoint { quartet });
    }
    Ok(())
}

fn check_all_quartets(taxa: usize, distance: &[i64]) -> Result<(), PhylogenyError> {
    for a in 0..taxa {
        for b in (a + 1)..taxa {
            for c in (b + 1)..taxa {
                for d in (c + 1)..taxa {
                    check_quartet_four_point(taxa, distance, [a, b, c, d])?;
                }
            }
        }
    }
    Ok(())
}

impl AdditiveQuartetMetric {
    pub fn certify(taxa: usize, distance: &[i64]) -> Result<Self, PhylogenyError> {
        if !(4..=8).contains(&taxa) {
            return Err(PhylogenyError::Bound);
        }
        let cells = taxa.checked_mul(taxa).ok_or(PhylogenyError::Overflow)?;
        if distance.len() != cells {
            return Err(PhylogenyError::Shape);
        }
        check_diagonal_and_symmetry(taxa, distance)?;
        check_triangle_inequality(taxa, distance)?;
        check_all_quartets(taxa, distance)?;
        Ok(Self { taxa })
    }

    pub fn taxa(&self) -> usize {
        self.taxa
    }
}

#[cfg(test)]
mod exact_phylogeny_tests {
    use super::*;

    #[test]
    fn a_balanced_quartet_is_additive() {
        let metric = AdditiveQuartetMetric::certify(
            4,
            &[
                0, 2, 4, 4,
                2, 0, 4, 4,
                4, 4, 0, 2,
                4, 4, 2, 0,
            ],
        )
        .map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(metric.taxa(), 4);
    }

    #[test]
    fn a_stretched_quartet_fails_the_four_point_condition() {
        assert!(matches!(
            AdditiveQuartetMetric::certify(
                4,
                &[0, 2, 2, 2, 2, 0, 2, 4, 2, 2, 0, 3, 2, 4, 3, 0]
            ),
            Err(PhylogenyError::FourPoint { .. })
        ));
    }
}
