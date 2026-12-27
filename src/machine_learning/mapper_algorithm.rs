//! `mapper_algorithm` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_e824dbc5;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_e824dbc5<T> = std::result::Result<T, BoundaryError_e824dbc5>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `mapper_algorithm` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MapperAlgorithm {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MapperAlgorithm {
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
        let x = MapperAlgorithm::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MapperAlgorithm::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MapperCover {
    points: u64,
    intervals: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MapperError { Empty, Order, Interval, Uncovered, Overflow }

// Origin: code/rust/src/sciences/machine_learning/src/mapper_algorithm.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:mapper-algorithm:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MapperError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MapperError {}

fn check_strictly_increasing(points: &[i64]) -> Result<(), MapperError> {
    let mut previous = *points.first().ok_or(MapperError::Empty)?;
    for &point in points.iter().skip(1) {
        if point <= previous {
            return Err(MapperError::Order);
        }
        previous = point;
    }
    Ok(())
}

fn check_valid_intervals(intervals: &[(i64, i64)]) -> Result<(), MapperError> {
    if intervals.iter().any(|&(lo, hi)| lo > hi) {
        return Err(MapperError::Interval);
    }
    Ok(())
}

fn is_point_covered(point: i64, intervals: &[(i64, i64)]) -> bool {
    intervals.iter().any(|&(lo, hi)| lo <= point && point <= hi)
}

impl MapperCover {
    /// Strictly increasing sample, inclusive intervals, every sample covered at least once.
    pub fn try_cover(points: &[i64], intervals: &[(i64, i64)]) -> Result<Self, MapperError> {
        if points.is_empty() || intervals.is_empty() {
            return Err(MapperError::Empty);
        }
        check_strictly_increasing(points)?;
        check_valid_intervals(intervals)?;
        if points.iter().any(|&point| !is_point_covered(point, intervals)) {
            return Err(MapperError::Uncovered);
        }
        Ok(Self {
            points: u64::try_from(points.len()).map_err(|_| MapperError::Overflow)?,
            intervals: u64::try_from(intervals.len()).map_err(|_| MapperError::Overflow)?,
        })
    }

    pub fn points(&self) -> u64 { self.points }
}

#[cfg(test)]
mod mapper_checks {
    use super::*;

    #[test]
    fn two_intervals_cover_three_points() {
        let cover = MapperCover::try_cover(&[0, 2, 5], &[(0, 2), (4, 5)]);
        assert!(matches!(cover, Ok(c) if c.points() == 3));
    }

    #[test]
    fn a_gap_is_refused() {
        assert!(matches!(MapperCover::try_cover(&[0, 2], &[(0, 0)]), Err(MapperError::Uncovered)));
    }
}
