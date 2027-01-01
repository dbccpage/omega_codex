//! L357 — Compressibility Witness
//!
//! **Operator:** Normalized compression distance on lambda I/O traces.
//!
//! ```text
//! NCD(x) = C(x) / |x|  where C = Lempel-Ziv complexity
//!
//! NCD ≤ 0.3  → Pass  (highly compressible — good structure)
//! NCD ≤ 0.7  → Warn  (moderate structure)
//! NCD >  0.7  → Halt  (near-random — no exploitable structure)
//! ```

use crate::ascent::algebra::lambdas::l301::purity_judge::GovernanceVerdict;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone)]
pub struct CompressionProfile {
    /// Original trace length in symbols.
    pub original_length: usize,
    /// Compressed length (e.g., LZ77 output size).
    pub compressed_length: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompressionVerdict {
    /// Normalized compression distance ∈ [0, 1].
    pub ncd: f64,
    pub verdict: GovernanceVerdict,
}

pub fn judge_compressibility(profile: &CompressionProfile) -> CompressionVerdict {
    let ncd = if profile.original_length > 0 {
        (profile.compressed_length as f64 / profile.original_length as f64).clamp(0.0, 1.0)
    } else {
        0.0
    };

    let verdict = if ncd <= 0.3 {
        GovernanceVerdict::Pass
    } else if ncd <= 0.7 {
        GovernanceVerdict::Warn
    } else {
        GovernanceVerdict::Halt
    };

    CompressionVerdict { ncd, verdict }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_highly_compressible() {
        let p = CompressionProfile {
            original_length: 1000,
            compressed_length: 100,
        };
        let v = judge_compressibility(&p);
        assert!((v.ncd - 0.1).abs() < 1e-10);
        assert_eq!(v.verdict, GovernanceVerdict::Pass);
    }

    #[test]
    fn test_random_data() {
        let p = CompressionProfile {
            original_length: 1000,
            compressed_length: 950,
        };
        let v = judge_compressibility(&p);
        assert!(v.ncd > 0.7);
        assert_eq!(v.verdict, GovernanceVerdict::Halt);
    }
}
