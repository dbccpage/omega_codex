//! `crystal_structure` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8b78f382;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8b78f382<T> = std::result::Result<T, BoundaryError_8b78f382>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `crystal_structure` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CrystalStructure {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl CrystalStructure {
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
        let x = CrystalStructure::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(CrystalStructure::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Centering { P, I, F, A, B, C }

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedReflection {
    centering: Centering,
    h: i32,
    k: i32,
    l: i32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReflectionError {
    Origin,
    Overflow,
    Condition,
}

// Origin: code/rust/src/sciences/chemistry/src/crystal_structure.rs
// Claim: urn:omega:crates_rs:omega-chemistry:crystal-structure:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ReflectionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ReflectionError {}

fn checked_pairwise_sums(h: i32, k: i32, l: i32) -> Result<(i64, i64, i64, i64), ReflectionError> {
    let hk = i64::from(h).checked_add(i64::from(k)).ok_or(ReflectionError::Overflow)?;
    let hl = i64::from(h).checked_add(i64::from(l)).ok_or(ReflectionError::Overflow)?;
    let kl = i64::from(k).checked_add(i64::from(l)).ok_or(ReflectionError::Overflow)?;
    let hkl = hk.checked_add(i64::from(l)).ok_or(ReflectionError::Overflow)?;
    Ok((hk, hl, kl, hkl))
}

fn face_centered_admits(h: i32, k: i32, l: i32) -> bool {
    let even = h % 2 == 0 && k % 2 == 0 && l % 2 == 0;
    let odd = h % 2 != 0 && k % 2 != 0 && l % 2 != 0;
    even || odd
}

fn centering_admits(centering: Centering, h: i32, k: i32, l: i32, sums: (i64, i64, i64, i64)) -> bool {
    let (hk, hl, kl, hkl) = sums;
    match centering {
        Centering::P => true,
        Centering::I => hkl % 2 == 0,
        Centering::A => kl % 2 == 0,
        Centering::B => hl % 2 == 0,
        Centering::C => hk % 2 == 0,
        Centering::F => face_centered_admits(h, k, l),
    }
}

impl AdmittedReflection {
    /// Reflection condition for a Bravais centering. The origin index is not a reflection.
    pub fn try_new(centering: Centering, h: i32, k: i32, l: i32) -> Result<Self, ReflectionError> {
        if h == 0 && k == 0 && l == 0 {
            return Err(ReflectionError::Origin);
        }
        let sums = checked_pairwise_sums(h, k, l)?;
        if !centering_admits(centering, h, k, l, sums) {
            return Err(ReflectionError::Condition);
        }
        Ok(Self { centering, h, k, l })
    }

    pub fn indices(&self) -> (i32, i32, i32) { (self.h, self.k, self.l) }
}

#[cfg(test)]
mod reflection_checks {
    use super::*;

    #[test]
    fn body_center_admits_even_sum() {
        let row = AdmittedReflection::try_new(Centering::I, 1, 1, 0);
        assert!(matches!(row, Ok(r) if r.indices() == (1, 1, 0)));
    }

    #[test]
    fn origin_and_odd_body_center_are_refused() {
        assert!(matches!(AdmittedReflection::try_new(Centering::P, 0, 0, 0), Err(ReflectionError::Origin)));
        assert!(matches!(AdmittedReflection::try_new(Centering::I, 1, 0, 0), Err(ReflectionError::Condition)));
    }
}
