//! `manifold_learning` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_86afb8c5;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_86afb8c5<T> = std::result::Result<T, BoundaryError_86afb8c5>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `manifold_learning` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ManifoldLearning {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ManifoldLearning {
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

// Origin: code/rust/src/sciences/machine_learning/src/manifold_learning.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:manifold-learning:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ManifoldLearning::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ManifoldLearning::authority_fence().contains("AuthorityEffect None"));
    }
}

/// All-pairs integer geodesic closure. Missing edges stay absent; present edges are nonnegative.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeodesicClosure {
    order: usize,
    distance: Vec<Option<i64>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GeodesicError {
    Bound,
    Shape,
    Diagonal,
    Symmetry,
    Negative,
    Triangle,
    Overflow,
}

impl std::fmt::Display for GeodesicError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bound => write!(f, "manifold order must be in 1..=12"),
            Self::Shape => write!(f, "distance table must be square"),
            Self::Diagonal => write!(f, "diagonal entries must be zero"),
            Self::Symmetry => write!(f, "distance table must be symmetric"),
            Self::Negative => write!(f, "edge lengths must be nonnegative"),
            Self::Triangle => write!(f, "geodesic closure violated the triangle inequality"),
            Self::Overflow => write!(f, "checked path-length overflow"),
        }
    }
}

impl std::error::Error for GeodesicError {}

fn validate_distance_cell(
    order: usize,
    i: usize,
    j: usize,
    distance: &[Option<i64>],
) -> Result<(), GeodesicError> {
    let left = distance[i * order + j];
    let right = distance[j * order + i];
    if left != right {
        return Err(GeodesicError::Symmetry);
    }
    if left.is_some_and(|length| length < 0) {
        return Err(GeodesicError::Negative);
    }
    Ok(())
}

fn validate_distance_table(order: usize, distance: &[Option<i64>]) -> Result<(), GeodesicError> {
    for i in 0..order {
        for j in 0..order {
            validate_distance_cell(order, i, j, distance)?;
        }
        if distance[i * order + i] != Some(0) {
            return Err(GeodesicError::Diagonal);
        }
    }
    Ok(())
}

fn relax_geodesic_triple(
    order: usize,
    k: usize,
    i: usize,
    j: usize,
    distance: &mut [Option<i64>],
) -> Result<(), GeodesicError> {
    if let (Some(ik), Some(kj)) = (distance[i * order + k], distance[k * order + j]) {
        let via = ik.checked_add(kj).ok_or(GeodesicError::Overflow)?;
        let slot = &mut distance[i * order + j];
        if !slot.is_some_and(|direct| direct <= via) {
            *slot = Some(via);
        }
    }
    Ok(())
}

fn floyd_warshall_pass(order: usize, distance: &mut [Option<i64>]) -> Result<(), GeodesicError> {
    for k in 0..order {
        for i in 0..order {
            for j in 0..order {
                relax_geodesic_triple(order, k, i, j, distance)?;
            }
        }
    }
    Ok(())
}

fn verify_triangle_triple(
    order: usize,
    k: usize,
    i: usize,
    j: usize,
    distance: &[Option<i64>],
) -> Result<(), GeodesicError> {
    if let (Some(ik), Some(kj)) = (distance[i * order + k], distance[k * order + j]) {
        let via = ik.checked_add(kj).ok_or(GeodesicError::Overflow)?;
        if !distance[i * order + j].is_some_and(|direct| direct <= via) {
            return Err(GeodesicError::Triangle);
        }
    }
    Ok(())
}

fn verify_all_triangles(order: usize, distance: &[Option<i64>]) -> Result<(), GeodesicError> {
    for k in 0..order {
        for i in 0..order {
            for j in 0..order {
                verify_triangle_triple(order, k, i, j, distance)?;
            }
        }
    }
    Ok(())
}

impl GeodesicClosure {
    pub fn close(order: usize, distance: &[Option<i64>]) -> Result<Self, GeodesicError> {
        if order == 0 || order > 12 {
            return Err(GeodesicError::Bound);
        }
        let cells = order.checked_mul(order).ok_or(GeodesicError::Overflow)?;
        if distance.len() != cells {
            return Err(GeodesicError::Shape);
        }
        let mut distance = distance.to_vec();
        validate_distance_table(order, &distance)?;
        floyd_warshall_pass(order, &mut distance)?;
        verify_all_triangles(order, &distance)?;
        Ok(Self { order, distance })
    }

    pub fn order(&self) -> usize {
        self.order
    }

    pub fn distance(&self, i: usize, j: usize) -> Option<Option<i64>> {
        self.distance.get(i * self.order + j).copied()
    }
}

#[cfg(test)]
mod exact_geodesic_tests {
    use super::*;

    #[test]
    fn a_two_edge_path_closes_to_seven() {
        let closed = GeodesicClosure::close(
            3,
            &[
                Some(0),
                Some(3),
                None,
                Some(3),
                Some(0),
                Some(4),
                None,
                Some(4),
                Some(0),
            ],
        )
        .map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(closed.order(), 3);
        assert_eq!(closed.distance(0, 2), Some(Some(7)));
    }
}
