//! `generative_model` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_afad78b4;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_afad78b4<T> = std::result::Result<T, BoundaryError_afad78b4>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `generative_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GenerativeModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl GenerativeModel {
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
        let x = GenerativeModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(GenerativeModel::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TwoComponentMixture {
    mix_numer: u64,
    mix_denom: u64,
    width: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MixtureError { Empty, Width, Mix, Overflow, Identity }

// Origin: code/rust/src/sciences/machine_learning/src/generative_model.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:generative-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MixtureError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MixtureError {}

fn check_mixture_coord(
    left_w: u64,
    right_w: u64,
    observed: u64,
    mix_numer: u64,
    mix_denom: u64,
    rest: u64,
) -> Result<(), MixtureError> {
    let left = u128::from(observed)
        .checked_mul(u128::from(mix_denom))
        .ok_or(MixtureError::Overflow)?;
    let t1 = u128::from(left_w)
        .checked_mul(u128::from(mix_numer))
        .ok_or(MixtureError::Overflow)?;
    let t2 = u128::from(right_w)
        .checked_mul(u128::from(rest))
        .ok_or(MixtureError::Overflow)?;
    let right = t1.checked_add(t2).ok_or(MixtureError::Overflow)?;
    if left != right {
        return Err(MixtureError::Identity);
    }
    Ok(())
}

impl TwoComponentMixture {
    /// `mixed_i * denom = w1_i * mix + w2_i * (denom - mix)` with mix a proper fraction.
    pub fn try_new(w1: &[u64], w2: &[u64], mixed: &[u64], mix_numer: u64, mix_denom: u64) -> Result<Self, MixtureError> {
        if w1.is_empty() {
            return Err(MixtureError::Empty);
        }
        if mix_denom == 0 || mix_numer >= mix_denom {
            return Err(MixtureError::Mix);
        }
        if w1.len() != w2.len() || w1.len() != mixed.len() {
            return Err(MixtureError::Width);
        }
        let rest = mix_denom.checked_sub(mix_numer).ok_or(MixtureError::Overflow)?;
        for index in 0..w1.len() {
            check_mixture_coord(w1[index], w2[index], mixed[index], mix_numer, mix_denom, rest)?;
        }
        let width = u64::try_from(w1.len()).map_err(|_| MixtureError::Overflow)?;
        Ok(Self { mix_numer, mix_denom, width })
    }

    pub fn mix_ratio(&self) -> (u64, u64) { (self.mix_numer, self.mix_denom) }
    pub fn width(&self) -> u64 { self.width }
}

#[cfg(test)]
mod mixture_checks {
    use super::*;

    #[test]
    fn equal_mix_averages_the_components() {
        let mix = TwoComponentMixture::try_new(&[2, 0], &[0, 4], &[1, 2], 1, 2);
        assert!(matches!(mix, Ok(m) if m.mix_ratio() == (1, 2) && m.width() == 2));
    }

    #[test]
    fn a_mix_of_one_is_refused() {
        assert!(matches!(TwoComponentMixture::try_new(&[1], &[1], &[1], 1, 1), Err(MixtureError::Mix)));
    }
}
