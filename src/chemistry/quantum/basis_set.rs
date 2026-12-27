//! `basis_set` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_9a119d19;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_9a119d19<T> = std::result::Result<T, BoundaryError_9a119d19>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `basis_set` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BasisSet {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl BasisSet {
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
        let x = BasisSet::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(BasisSet::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Angular-momentum shell: cartesian count `(l+1)(l+2)/2` and spherical count `2l+1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AngularShell {
    angular_momentum: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AngularShellError {
    CountOverflow,
    CartesianBelowSpherical { cartesian: u32, spherical: u32 },
}

// Origin: code/rust/src/sciences/chemistry/src/basis_set.rs
// Claim: urn:omega:crates_rs:omega-chemistry:basis-set:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AngularShellError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AngularShellError {}

impl AngularShell {
    pub fn try_new(angular_momentum: u32) -> Result<Self, AngularShellError> {
        let shell = Self { angular_momentum };
        let _ = shell.cartesian_count()?;
        let _ = shell.spherical_count()?;
        Ok(shell)
    }

    pub fn cartesian_count(&self) -> Result<u32, AngularShellError> {
        let left = self
            .angular_momentum
            .checked_add(1)
            .ok_or(AngularShellError::CountOverflow)?;
        let right = self
            .angular_momentum
            .checked_add(2)
            .ok_or(AngularShellError::CountOverflow)?;
        left.checked_mul(right)
            .map(|v| v / 2)
            .ok_or(AngularShellError::CountOverflow)
    }

    pub fn spherical_count(&self) -> Result<u32, AngularShellError> {
        self.angular_momentum
            .checked_mul(2)
            .and_then(|v| v.checked_add(1))
            .ok_or(AngularShellError::CountOverflow)
    }

    pub fn cartesian_excess(&self) -> Result<u32, AngularShellError> {
        let cartesian = self.cartesian_count()?;
        let spherical = self.spherical_count()?;
        cartesian.checked_sub(spherical).ok_or(AngularShellError::CartesianBelowSpherical {
            cartesian,
            spherical,
        })
    }
}

#[cfg(test)]
mod angular_shell_witness {
    use super::*;

    #[test]
    fn d_shell_has_six_cartesian_and_five_spherical_functions() {
        let shell = AngularShell::try_new(2).ok();
        assert_eq!(shell.and_then(|s| s.cartesian_count().ok()), Some(6));
        assert_eq!(shell.and_then(|s| s.spherical_count().ok()), Some(5));
        assert_eq!(shell.and_then(|s| s.cartesian_excess().ok()), Some(1));
    }
}
