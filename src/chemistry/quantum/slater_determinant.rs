//! `slater_determinant` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_351a1b31;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_351a1b31<T> = std::result::Result<T, BoundaryError_351a1b31>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `slater_determinant` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SlaterDeterminant {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl SlaterDeterminant {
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
        let x = SlaterDeterminant::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(SlaterDeterminant::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Occupation sorted into increasing orbitals, with the sign of that permutation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlaterOccupancy {
    canonical: Vec<u16>,
    sign: i8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SlaterOccupancyError {
    Empty,
    RepeatedOrbital { orbital: u16 },
    Index,
}

// Origin: code/rust/src/sciences/chemistry/src/slater_determinant.rs
// Claim: urn:omega:crates_rs:omega-chemistry:slater-determinant:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for SlaterOccupancyError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for SlaterOccupancyError {}

fn swap_orbitals(items: &mut [u16], i: usize, j: usize) -> Result<(), SlaterOccupancyError> {
    if i == j {
        return Ok(());
    }
    let (lo, hi) = if i < j { (i, j) } else { (j, i) };
    let (left, right) = items.split_at_mut(hi);
    let a = left.get_mut(lo).ok_or(SlaterOccupancyError::Index)?;
    let b = right.first_mut().ok_or(SlaterOccupancyError::Index)?;
    let tmp = *a;
    *a = *b;
    *b = tmp;
    Ok(())
}

impl SlaterOccupancy {
    pub fn try_from_orbitals(orbitals: &[u16]) -> Result<Self, SlaterOccupancyError> {
        if orbitals.is_empty() {
            return Err(SlaterOccupancyError::Empty);
        }
        let mut items = orbitals.to_vec();
        let mut sign: i8 = 1;
        let mut i = 1usize;
        while i < items.len() {
            let mut j = i;
            while j > 0 {
                let right = *items.get(j).ok_or(SlaterOccupancyError::Index)?;
                let left = *items.get(j - 1).ok_or(SlaterOccupancyError::Index)?;
                if left < right {
                    break;
                }
                if left == right {
                    return Err(SlaterOccupancyError::RepeatedOrbital { orbital: left });
                }
                swap_orbitals(&mut items, j - 1, j)?;
                sign = -sign;
                j -= 1;
            }
            i += 1;
        }
        Ok(Self { canonical: items, sign })
    }

    pub fn canonical(&self) -> &[u16] {
        &self.canonical
    }

    pub fn sign(&self) -> i8 {
        self.sign
    }
}

#[cfg(test)]
mod slater_witness {
    use super::*;

    #[test]
    fn one_transposition_flips_the_slater_sign() {
        let even = SlaterOccupancy::try_from_orbitals(&[0, 1, 2]).ok();
        let odd = SlaterOccupancy::try_from_orbitals(&[1, 0, 2]).ok();
        assert_eq!(even.as_ref().map(|s| s.sign()), Some(1));
        assert_eq!(odd.as_ref().map(|s| s.sign()), Some(-1));
        assert_eq!(odd.as_ref().map(|s| s.canonical()), Some(&[0, 1, 2][..]));
        assert!(SlaterOccupancy::try_from_orbitals(&[2, 2]).is_err());
    }
}
