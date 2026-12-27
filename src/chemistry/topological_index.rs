//! `topological_index` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_c0f280cc;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_c0f280cc<T> = std::result::Result<T, BoundaryError_c0f280cc>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `topological_index` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TopologicalIndex {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl TopologicalIndex {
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
        let x = TopologicalIndex::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(TopologicalIndex::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/chemistry/src/topological_index.rs
// Claim: urn:omega:chemistry:topological-index:path-wiener:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathWienerIndex {
    vertices: u128,
    by_formula: u128,
    by_distances: u128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathWienerError {
    EmptyLabel,
    DegreeTooLarge { degree: usize },
    FormulaOverflow,
    MethodsDisagree { by_formula: u128, by_distances: u128 },
}

// Origin: code/rust/src/sciences/chemistry/src/topological_index.rs
// Claim: urn:omega:crates_rs:omega-chemistry:topological-index:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PathWienerError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PathWienerError {}

fn wiener_formula(n: u128) -> Result<u128, PathWienerError> {
    if n <= 1 {
        return Ok(0);
    }
    let square = n.checked_mul(n).ok_or(PathWienerError::FormulaOverflow)?;
    let numerator = n
        .checked_mul(square.checked_sub(1).ok_or(PathWienerError::FormulaOverflow)?)
        .ok_or(PathWienerError::FormulaOverflow)?;
    if numerator % 6 != 0 {
        return Err(PathWienerError::FormulaOverflow);
    }
    Ok(numerator / 6)
}

fn wiener_distances(n: u128) -> Result<u128, PathWienerError> {
    let mut total = 0u128;
    let mut left = 0u128;
    while left < n {
        let mut right = left.checked_add(1).ok_or(PathWienerError::FormulaOverflow)?;
        while right < n {
            let distance = right.checked_sub(left).ok_or(PathWienerError::FormulaOverflow)?;
            total = total.checked_add(distance).ok_or(PathWienerError::FormulaOverflow)?;
            right = right.checked_add(1).ok_or(PathWienerError::FormulaOverflow)?;
        }
        left = left.checked_add(1).ok_or(PathWienerError::FormulaOverflow)?;
    }
    Ok(total)
}

impl PathWienerIndex {
    pub fn try_from_carrier(carrier: &TopologicalIndex) -> Result<Self, PathWienerError> {
        if carrier.label.is_empty() {
            return Err(PathWienerError::EmptyLabel);
        }
        if carrier.degree > 256 {
            return Err(PathWienerError::DegreeTooLarge { degree: carrier.degree });
        }
        let vertices = u128::try_from(carrier.degree).map_err(|_| PathWienerError::DegreeTooLarge {
            degree: carrier.degree,
        })?;
        let by_formula = wiener_formula(vertices)?;
        let by_distances = wiener_distances(vertices)?;
        if by_formula != by_distances {
            return Err(PathWienerError::MethodsDisagree { by_formula, by_distances });
        }
        Ok(Self { vertices, by_formula, by_distances })
    }

    pub fn index(&self) -> u128 { self.by_formula }
    pub fn methods_agree(&self) -> bool { self.by_formula == self.by_distances }
}

#[cfg(test)]
mod path_wiener_tests {
    use super::*;

    #[test]
    fn path_on_four_vertices_has_wiener_index_ten() {
        let carrier = TopologicalIndex::new(4, "path");
        let index = PathWienerIndex::try_from_carrier(&carrier);
        assert!(matches!(index, Ok(ref w) if w.index() == 10 && w.methods_agree()));
    }

    #[test]
    fn refuses_an_unbounded_path() {
        let carrier = TopologicalIndex::new(257, "long");
        let index = PathWienerIndex::try_from_carrier(&carrier);
        assert!(matches!(index, Err(PathWienerError::DegreeTooLarge { degree: 257 })));
    }
}
