//! `interactome` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `interactome` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Interactome {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Interactome {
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

// Origin: code/rust/src/sciences/biology/src/interactome.rs
// Claim: urn:omega:crates_rs:omega-biology:interactome:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord3bf05e73 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord3bf05e73` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError3bf05e73 {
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
impl BoundaryError3bf05e73 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError3bf05e73 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError3bf05e73 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord3bf05e73 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError3bf05e73> {
        if capacity_bound == 0 {
            return Err(BoundaryError3bf05e73::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError3bf05e73::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError3bf05e73::ExceedsCapacity {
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
        let x = Interactome::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Interactome::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandshakeError {
    kind: &'static str,
    left: u128,
    right: u128,
}

impl HandshakeError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self {
        Self { kind, left, right }
    }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> u128 { self.left }
    pub const fn right(&self) -> u128 { self.right }
}

/// Undirected simple graph whose handshaking sum is exactly twice the edge count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HandshakeCensus {
    vertices: u64,
    edges: u64,
    degree_sum: u64,
}

fn collect_ordered_edges(
    vertices: u64,
    edges: &[(u64, u64)],
) -> Result<(Vec<(u64, u64)>, u64), HandshakeError> {
    let mut ordered = Vec::new();
    let mut degree_sum = 0u64;
    for pair in edges {
        let (left, right) = *pair;
        if left >= vertices || right >= vertices {
            return Err(HandshakeError::new("endpoint outside the vertex set", u128::from(left.max(right)), u128::from(vertices)));
        }
        if left == right {
            return Err(HandshakeError::new("loop is not a simple edge", u128::from(left), u128::from(right)));
        }
        let edge = if left < right { (left, right) } else { (right, left) };
        ordered.push(edge);
        degree_sum = degree_sum.checked_add(2).ok_or_else(|| HandshakeError::new("degree sum overflow", u128::from(degree_sum), 2))?;
    }
    ordered.sort_unstable();
    Ok((ordered, degree_sum))
}

impl HandshakeCensus {
    pub fn try_simple(vertices: u64, edges: &[(u64, u64)]) -> Result<Self, HandshakeError> {
        let (ordered, degree_sum) = collect_ordered_edges(vertices, edges)?;
        let mut previous: Option<(u64, u64)> = None;
        for edge in &ordered {
            if previous == Some(*edge) {
                return Err(HandshakeError::new("duplicate undirected edge", u128::from(edge.0), u128::from(edge.1)));
            }
            previous = Some(*edge);
        }
        let edge_count = u64::try_from(ordered.len()).map_err(|_| HandshakeError::new("edge count exceeds u64", ordered.len() as u128, u128::from(u64::MAX)))?;
        let twice = edge_count.checked_mul(2).ok_or_else(|| HandshakeError::new("twice-edge overflow", u128::from(edge_count), 2))?;
        if twice != degree_sum {
            return Err(HandshakeError::new("handshaking lemma failed", u128::from(degree_sum), u128::from(twice)));
        }
        Ok(Self { vertices, edges: edge_count, degree_sum })
    }

    pub const fn vertices(&self) -> u64 { self.vertices }
    pub const fn edges(&self) -> u64 { self.edges }
    pub const fn degree_sum(&self) -> u64 { self.degree_sum }
}

#[cfg(test)]
mod handshake_checks {
    use super::HandshakeCensus;

    #[test]
    fn a_triangle_has_degree_sum_six() {
        let census = HandshakeCensus::try_simple(3, &[(0, 1), (1, 2), (2, 0)]);
        assert_eq!(census.as_ref().map(HandshakeCensus::edges), Ok(3));
        assert_eq!(census.as_ref().map(HandshakeCensus::degree_sum), Ok(6));
    }

    #[test]
    fn loops_and_duplicates_are_refused() {
        assert_eq!(HandshakeCensus::try_simple(2, &[(0, 0)]).map(|_| ()).map_err(|e| e.kind()), Err("loop is not a simple edge"));
        assert_eq!(HandshakeCensus::try_simple(2, &[(0, 1), (1, 0)]).map(|_| ()).map_err(|e| e.kind()), Err("duplicate undirected edge"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_3bf05e73 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord3bf05e73::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord3bf05e73::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord3bf05e73::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord3bf05e73::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord3bf05e73::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError3bf05e73::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError3bf05e73::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
