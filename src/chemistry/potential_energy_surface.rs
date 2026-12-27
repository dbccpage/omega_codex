//! `potential_energy_surface` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_e78a0dc7;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_e78a0dc7<T> = std::result::Result<T, BoundaryError_e78a0dc7>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `potential_energy_surface` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PotentialEnergySurface {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PotentialEnergySurface {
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
        let x = PotentialEnergySurface::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PotentialEnergySurface::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SurfaceError {
    Shape,
    NoInteriorWell,
    NotUnique { index: usize },
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/potential_energy_surface.rs
// Claim: urn:omega:crates_rs:omega-chemistry:potential-energy-surface:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for SurfaceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for SurfaceError {}

/// A one-dimensional integer energy sample with a unique strict interior minimum.
/// Carrier degree is the number of samples.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InteriorWell {
    samples: Vec<i64>,
    index: usize,
    left_barrier: i64,
    right_barrier: i64,
}

fn find_unique_minimum(samples: &[i64]) -> Result<(usize, i64), SurfaceError> {
    let mut best_index = 0usize;
    let mut best_value = *samples.first().ok_or(SurfaceError::Shape)?;
    let mut tied = false;
    for (index, value) in samples.iter().copied().enumerate().skip(1) {
        if value < best_value {
            best_value = value;
            best_index = index;
            tied = false;
        } else if value == best_value {
            tied = true;
        }
    }
    if tied {
        return Err(SurfaceError::NotUnique { index: best_index });
    }
    Ok((best_index, best_value))
}

fn compute_well_barriers(samples: &[i64], best_value: i64) -> Result<(i64, i64), SurfaceError> {
    let left = *samples.first().ok_or(SurfaceError::Shape)?;
    let right = *samples.last().ok_or(SurfaceError::Shape)?;
    let left_barrier = left.checked_sub(best_value).ok_or(SurfaceError::Overflow)?;
    let right_barrier = right.checked_sub(best_value).ok_or(SurfaceError::Overflow)?;
    if left_barrier <= 0 || right_barrier <= 0 {
        return Err(SurfaceError::NoInteriorWell);
    }
    Ok((left_barrier, right_barrier))
}

impl InteriorWell {
    pub fn try_from_carrier(carrier: &PotentialEnergySurface, samples: Vec<i64>) -> Result<Self, SurfaceError> {
        if carrier.degree < 3 || samples.len() != carrier.degree {
            return Err(SurfaceError::Shape);
        }
        let (best_index, best_value) = find_unique_minimum(&samples)?;
        if best_index == 0 || best_index + 1 == samples.len() {
            return Err(SurfaceError::NoInteriorWell);
        }
        let (left_barrier, right_barrier) = compute_well_barriers(&samples, best_value)?;
        Ok(Self { samples, index: best_index, left_barrier, right_barrier })
    }

    pub fn index(&self) -> usize { self.index }
    pub fn left_barrier(&self) -> i64 { self.left_barrier }
    pub fn right_barrier(&self) -> i64 { self.right_barrier }
    pub fn samples(&self) -> &[i64] { &self.samples }
}

#[cfg(test)]
mod surface_tests {
    use super::*;

    #[test]
    fn unique_interior_minimum_records_barriers() {
        let carrier = PotentialEnergySurface::new(3, "morse-slice");
        let well = InteriorWell::try_from_carrier(&carrier, vec![3, 1, 4]);
        assert!(matches!(well, Ok(ref well) if well.index() == 1 && well.left_barrier() == 2 && well.right_barrier() == 3));
    }

    #[test]
    fn endpoint_minimum_is_not_an_interior_well() {
        let carrier = PotentialEnergySurface::new(3, "slope");
        let well = InteriorWell::try_from_carrier(&carrier, vec![0, 1, 2]);
        assert!(matches!(well, Err(SurfaceError::NoInteriorWell)));
    }
}
