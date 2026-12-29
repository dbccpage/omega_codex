/// A finite probability mass is a nonempty list of integer weights that sum
/// to a positive normalizer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteMassWitness {
    bins: u32,
    total: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FiniteMassError {
    Empty,
    ZeroNormalizer,
    Overflow,
    NotNormalized { total: u64, normalizer: u64 },
}

// Origin: code/rust/src/engine/engine_finite_probability/src/lib.rs
// Claim: urn:omega:crates_rs:omega-finite-probability:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for FiniteMassError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for FiniteMassError {}

impl FiniteMassWitness {
    pub fn admit(weights: &[u64], normalizer: u64) -> Result<Self, FiniteMassError> {
        if weights.is_empty() {
            return Err(FiniteMassError::Empty);
        }
        if normalizer == 0 {
            return Err(FiniteMassError::ZeroNormalizer);
        }
        let mut total = 0u64;
        for weight in weights {
            total = total.checked_add(*weight).ok_or(FiniteMassError::Overflow)?;
        }
        if total != normalizer {
            return Err(FiniteMassError::NotNormalized { total, normalizer });
        }
        let bins = u32::try_from(weights.len()).map_err(|_| FiniteMassError::Overflow)?;
        Ok(Self { bins, total })
    }

    pub fn total(&self) -> u64 {
        self.total
    }
}

#[cfg(test)]
mod finite_mass_witness_tests {
    use super::*;

    #[test]
    fn weights_sum_to_the_normalizer() {
        let admitted = FiniteMassWitness::admit(&[1, 2, 3], 6);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.total()), Some(6));
        assert!(matches!(
            FiniteMassWitness::admit(&[1, 2], 4),
            Err(FiniteMassError::NotNormalized {
                total: 3,
                normalizer: 4
            })
        ));
    }
}
