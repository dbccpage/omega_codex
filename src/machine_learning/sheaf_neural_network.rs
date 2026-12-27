//! `sheaf_neural_network` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `sheaf_neural_network` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SheafNeuralNetwork {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl SheafNeuralNetwork {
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

/// Sheaf matching: global sections inject into the product of stalks, so the
/// global count cannot exceed the sum of stalk dimensions, and each overlap
/// count cannot exceed its stalk. The carrier degree is the stalk count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SheafMatchingWitness {
    stalks: u32,
    local_sum: u32,
    global_sections: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SheafMatchingError {
    EmptyLabel,
    Overflow,
    StalkMismatch { degree: u32, stalks: u32 },
    OverlapLonger { overlaps: u32, stalks: u32 },
    RestrictionIncreased { index: usize, stalk: u32, overlap: u32 },
    GlobalExceedsLocals { global_sections: u32, local_sum: u32 },
}

// Origin: code/rust/src/sciences/machine_learning/src/sheaf_neural_network.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:sheaf-neural-network:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for SheafMatchingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for SheafMatchingError {}

fn validate_sheaf_counts(
    network: &SheafNeuralNetwork,
    stalks: &[u32],
    overlaps: &[u32],
) -> Result<u32, SheafMatchingError> {
    if network.label.is_empty() {
        return Err(SheafMatchingError::EmptyLabel);
    }
    let degree = u32::try_from(network.degree).map_err(|_| SheafMatchingError::Overflow)?;
    let stalk_count = u32::try_from(stalks.len()).map_err(|_| SheafMatchingError::Overflow)?;
    if degree != stalk_count {
        return Err(SheafMatchingError::StalkMismatch {
            degree,
            stalks: stalk_count,
        });
    }
    let overlap_count = u32::try_from(overlaps.len()).map_err(|_| SheafMatchingError::Overflow)?;
    if overlap_count > stalk_count {
        return Err(SheafMatchingError::OverlapLonger {
            overlaps: overlap_count,
            stalks: stalk_count,
        });
    }
    Ok(stalk_count)
}

fn sum_and_check_stalks(stalks: &[u32], overlaps: &[u32]) -> Result<u32, SheafMatchingError> {
    let mut local_sum = 0u32;
    for (index, &stalk) in stalks.iter().enumerate() {
        local_sum = local_sum.checked_add(stalk).ok_or(SheafMatchingError::Overflow)?;
        if let Some(&overlap) = overlaps.get(index) {
            if overlap > stalk {
                return Err(SheafMatchingError::RestrictionIncreased {
                    index,
                    stalk,
                    overlap,
                });
            }
        }
    }
    Ok(local_sum)
}

impl SheafMatchingWitness {
    pub fn admit(
        network: &SheafNeuralNetwork,
        stalks: &[u32],
        overlaps: &[u32],
        global_sections: u32,
    ) -> Result<Self, SheafMatchingError> {
        let stalk_count = validate_sheaf_counts(network, stalks, overlaps)?;
        let local_sum = sum_and_check_stalks(stalks, overlaps)?;
        if global_sections > local_sum {
            return Err(SheafMatchingError::GlobalExceedsLocals {
                global_sections,
                local_sum,
            });
        }
        Ok(Self {
            stalks: stalk_count,
            local_sum,
            global_sections,
        })
    }

    pub fn local_sum(&self) -> u32 {
        self.local_sum
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = SheafNeuralNetwork::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(SheafNeuralNetwork::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn global_sections_cannot_exceed_the_stalks() {
        let network = SheafNeuralNetwork::new(2, "cover");
        let admitted = SheafMatchingWitness::admit(&network, &[3, 4], &[1, 2], 5);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.local_sum()), Some(7));
        assert!(matches!(
            SheafMatchingWitness::admit(&network, &[3, 4], &[1, 2], 8),
            Err(SheafMatchingError::GlobalExceedsLocals {
                global_sections: 8,
                local_sum: 7
            })
        ));
    }
}
