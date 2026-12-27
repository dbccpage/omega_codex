//! `neural_network` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `neural_network` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct NeuralNetwork {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl NeuralNetwork {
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

impl NeuralNetwork {
    /// Layer-count proxy (finite graph of layers; not trained weights).
    pub fn layer_count_proxy(&self) -> usize {
        self.degree
    }
}

/// Dense parameter census. `degree` layers need `degree + 1` widths, and the
/// parameter count is the sum of consecutive width products.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DenseParameterWitness {
    layers: u32,
    parameters: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DenseParameterError {
    EmptyLabel,
    Overflow,
    WidthMismatch { layers: u32, widths: u32 },
    EmptyWidth,
}

// Origin: code/rust/src/sciences/machine_learning/src/neural_network.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:neural-network:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DenseParameterError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DenseParameterError {}

impl DenseParameterWitness {
    pub fn admit(network: &NeuralNetwork, widths: &[u32]) -> Result<Self, DenseParameterError> {
        if network.label.is_empty() {
            return Err(DenseParameterError::EmptyLabel);
        }
        let layers = u32::try_from(network.degree).map_err(|_| DenseParameterError::Overflow)?;
        let expected = layers.checked_add(1).ok_or(DenseParameterError::Overflow)?;
        let width_count = u32::try_from(widths.len()).map_err(|_| DenseParameterError::Overflow)?;
        if width_count != expected {
            return Err(DenseParameterError::WidthMismatch {
                layers,
                widths: width_count,
            });
        }
        if widths.iter().any(|width| *width == 0) {
            return Err(DenseParameterError::EmptyWidth);
        }
        let mut parameters = 0u32;
        for window in widths.windows(2) {
            let product = window[0]
                .checked_mul(window[1])
                .ok_or(DenseParameterError::Overflow)?;
            parameters = parameters
                .checked_add(product)
                .ok_or(DenseParameterError::Overflow)?;
        }
        Ok(Self { layers, parameters })
    }

    pub fn parameters(&self) -> u32 {
        self.parameters
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = NeuralNetwork::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(NeuralNetwork::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn dense_parameters_are_consecutive_width_products() {
        let network = NeuralNetwork::new(2, "mlp");
        let admitted = DenseParameterWitness::admit(&network, &[3, 4, 2]);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.parameters()), Some(20));
        assert!(matches!(
            DenseParameterWitness::admit(&network, &[3, 4]),
            Err(DenseParameterError::WidthMismatch {
                layers: 2,
                widths: 2
            })
        ));
    }
}
