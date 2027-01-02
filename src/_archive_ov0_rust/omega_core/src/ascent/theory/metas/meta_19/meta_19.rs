//! --- yaml
//! title: Meta 19
//! file_name: meta_19.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-19: Kolmogorov (Harpagon) — Minimal Description Length
//!
//! FSP question: "Is this the minimal description?"
//!
//! Computes a compressibility estimate: the ratio of compressed vs raw
//! representation size. A description is ℓ¹-optimal iff no shorter
//! equivalent exists within the tower's expressivity.

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::ascent::{AscentLevel, FspView};

/// Kolmogorov complexity estimate for a description.
#[derive(Debug, Clone)]
pub struct DescriptionComplexity {
    /// Raw length of the description (in structural units: nodes, edges, etc.)
    pub raw_length: usize,
    /// Compressed length after redundancy removal.
    pub compressed_length: usize,
    /// Number of distinct symbols / operators used.
    pub alphabet_size: usize,
    /// Number of repeated substructures detected.
    pub repeated_patterns: usize,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum MinimalityVerdict {
    /// Already minimal (compression ratio ≈ 1.0).
    Minimal,
    /// Compressible — shorter description exists.
    Compressible { compression_ratio: f64 },
    /// Redundant — significant waste (ratio < 0.5).
    Redundant { compression_ratio: f64 },
    /// Cannot assess.
    Indeterminate,
}

impl DescriptionComplexity {
    /// Compression ratio: compressed / raw. 1.0 = incompressible, 0.0 = trivial.
    pub fn compression_ratio(&self) -> f64 {
        if self.raw_length == 0 {
            return 1.0;
        }
        self.compressed_length as f64 / self.raw_length as f64
    }

    /// Shannon entropy estimate: log₂(alphabet_size) * compressed_length.
    pub fn entropy_estimate(&self) -> f64 {
        if self.alphabet_size <= 1 {
            return 0.0;
        }
        (self.alphabet_size as f64).log2() * self.compressed_length as f64
    }

    /// Classify minimality.
    pub fn classify(&self) -> MinimalityVerdict {
        if self.raw_length == 0 {
            return MinimalityVerdict::Indeterminate;
        }
        let ratio = self.compression_ratio();
        if ratio >= 0.95 {
            MinimalityVerdict::Minimal
        } else if ratio >= 0.5 {
            MinimalityVerdict::Compressible {
                compression_ratio: ratio,
            }
        } else {
            MinimalityVerdict::Redundant {
                compression_ratio: ratio,
            }
        }
    }

    /// Project to OmegaVerdict.
    pub fn to_verdict(&self) -> OmegaVerdict {
        match self.classify() {
            MinimalityVerdict::Minimal => OmegaVerdict::Diamond,
            MinimalityVerdict::Compressible { .. } => OmegaVerdict::Goo,
            MinimalityVerdict::Redundant { .. } => OmegaVerdict::Coal,
            MinimalityVerdict::Indeterminate => OmegaVerdict::Void,
        }
    }
}

pub struct Meta19;

impl AscentLevel for Meta19 {
    type Object = DescriptionComplexity;
    fn character() -> &'static str {
        "Harpagon"
    }
    fn level() -> u8 {
        19
    }
}

impl Meta19 {
    pub fn lift(
        raw: usize,
        compressed: usize,
        alphabet: usize,
        patterns: usize,
    ) -> DescriptionComplexity {
        DescriptionComplexity {
            raw_length: raw,
            compressed_length: compressed,
            alphabet_size: alphabet,
            repeated_patterns: patterns,
        }
    }
    pub fn forget(d: &DescriptionComplexity) -> MinimalityVerdict {
        d.classify()
    }
    pub fn fsp_reduction(d: &DescriptionComplexity) -> FspView {
        FspView {
            level: 19,
            character: "Harpagon",
            description: format!(
                "raw={}, compressed={}, ratio={:.4}, {:?}",
                d.raw_length,
                d.compressed_length,
                d.compression_ratio(),
                d.classify()
            ),
            classification: None,
            problem: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_minimal() {
        let d = DescriptionComplexity {
            raw_length: 100,
            compressed_length: 98,
            alphabet_size: 10,
            repeated_patterns: 0,
        };
        assert!(matches!(d.classify(), MinimalityVerdict::Minimal));
        assert_eq!(d.to_verdict(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_compressible() {
        let d = DescriptionComplexity {
            raw_length: 100,
            compressed_length: 60,
            alphabet_size: 10,
            repeated_patterns: 5,
        };
        assert!(matches!(
            d.classify(),
            MinimalityVerdict::Compressible { .. }
        ));
        assert_eq!(d.to_verdict(), OmegaVerdict::Goo);
    }

    #[test]
    fn test_redundant() {
        let d = DescriptionComplexity {
            raw_length: 100,
            compressed_length: 20,
            alphabet_size: 3,
            repeated_patterns: 15,
        };
        assert!(matches!(d.classify(), MinimalityVerdict::Redundant { .. }));
        assert_eq!(d.to_verdict(), OmegaVerdict::Coal);
    }

    #[test]
    fn test_empty_indeterminate() {
        let d = DescriptionComplexity {
            raw_length: 0,
            compressed_length: 0,
            alphabet_size: 0,
            repeated_patterns: 0,
        };
        assert_eq!(d.to_verdict(), OmegaVerdict::Void);
    }

    #[test]
    fn test_entropy_estimate() {
        let d = DescriptionComplexity {
            raw_length: 100,
            compressed_length: 50,
            alphabet_size: 8,
            repeated_patterns: 3,
        };
        // log₂(8) = 3.0, so entropy ≈ 3.0 * 50 = 150.0
        assert!((d.entropy_estimate() - 150.0).abs() < 1e-10);
    }

    #[test]
    fn test_ascent_level() {
        assert_eq!(Meta19::character(), "Harpagon");
        assert_eq!(Meta19::level(), 19);
    }
}
