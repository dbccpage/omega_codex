//! # L092 — Modern Cryptography
//! status: Coal
//! Lattice-based cryptography, zero-knowledge proofs, post-quantum security.
//! Tower: down → l037 (number theory), l044 (tensor over modules = lattices)
//! up → l108 (Omega Engine security layer)

/// Learning With Errors (LWE): the hardness assumption for post-quantum crypto.
/// Given (A, b=As+e) where A random, s secret, e small error — find s.
pub struct LWEProblem {
    pub n: usize,
    pub q: u64,
    pub error_bound: u64,
}
impl LWEProblem {
    pub fn is_hard_regime(&self) -> bool {
        self.q > self.n as u64 * self.error_bound
    }
    pub fn security_bits(&self) -> f64 {
        (self.n as f64) * (self.q as f64).log2() / 2.0
    }
}

/// Hash commitment: commit(m, r) = H(m ∥ r). Binding and hiding.
pub fn commitment_is_hiding(randomness_bits: u32) -> bool {
    randomness_bits >= 128
}
pub fn commitment_is_binding(collision_resistance_bits: u32) -> bool {
    collision_resistance_bits >= 128
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_lwe_hard() {
        let l = LWEProblem {
            n: 256,
            q: 2048,
            error_bound: 4,
        };
        assert!(l.is_hard_regime());
    }
}
