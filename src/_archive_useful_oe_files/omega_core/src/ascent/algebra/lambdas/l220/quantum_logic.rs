//! # L220 — Quantum Logic
//!
//! Quantum logic replaces Boolean algebras with orthomodular lattices:
//! the lattice of closed subspaces of a Hilbert space.
//!
//! Key differences from classical logic:
//! - Distributivity FAILS: a ∧ (b ∨ c) ≠ (a ∧ b) ∨ (a ∧ c)
//! - Orthomodularity holds: a ≤ b → b = a ∨ (a⊥ ∧ b)
//! - Complementation: every element has an orthocomplement a⊥
//!
//! ## Tower bridges
//! ```text
//! down → L013 (Hilbert spaces: subspace lattice)
//! up   → L242 (Boolean algebra: classical limit where distributivity holds)
//! ```

use serde::{Deserialize, Serialize};

/// An element of a finite orthomodular lattice represented by a projection.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Projection {
    /// Name of the observable.
    pub name: String,
    /// The projection matrix (for a finite-dimensional Hilbert space).
    pub eigenvalues: Vec<f64>,
}

/// An orthomodular lattice element.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct OrthomodularElement {
    /// Bit vector representing the subspace.
    pub bits: Vec<bool>,
}

impl OrthomodularElement {
    pub fn new(bits: Vec<bool>) -> Self {
        Self { bits }
    }

    /// Orthocomplement: a⊥ = ¬a (bitwise negation).
    pub fn orthocomplement(&self) -> Self {
        Self {
            bits: self.bits.iter().map(|b| !b).collect(),
        }
    }

    /// Meet: a ∧ b = intersection (bitwise AND).
    pub fn meet(&self, other: &Self) -> Self {
        Self {
            bits: self
                .bits
                .iter()
                .zip(&other.bits)
                .map(|(a, b)| *a && *b)
                .collect(),
        }
    }

    /// Join: a ∨ b = span (bitwise OR for commuting projections).
    pub fn join(&self, other: &Self) -> Self {
        Self {
            bits: self
                .bits
                .iter()
                .zip(&other.bits)
                .map(|(a, b)| *a || *b)
                .collect(),
        }
    }

    /// Dimension (rank of the projection).
    pub fn rank(&self) -> usize {
        self.bits.iter().filter(|&&b| b).count()
    }

    /// Check if a ≤ b (subspace containment).
    pub fn leq(&self, other: &Self) -> bool {
        self.bits.iter().zip(&other.bits).all(|(a, b)| !a || *b)
    }

    /// Check orthomodularity: a ≤ b → b = a ∨ (a⊥ ∧ b).
    pub fn check_orthomodularity(&self, b: &Self) -> bool {
        if !self.leq(b) {
            return true;
        } // Condition is vacuous
        let rhs = self.join(&self.orthocomplement().meet(b));
        rhs == *b
    }
}

/// Check if distributivity holds (it shouldn't for general quantum logic).
pub fn check_distributivity(
    a: &OrthomodularElement,
    b: &OrthomodularElement,
    c: &OrthomodularElement,
) -> bool {
    let lhs = a.meet(&b.join(c));
    let rhs = a.meet(b).join(&a.meet(c));
    lhs == rhs
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_orthocomplement() {
        let a = OrthomodularElement::new(vec![true, false, true]);
        let a_perp = a.orthocomplement();
        assert_eq!(a_perp.bits, vec![false, true, false]);
        // a ∧ a⊥ = 0
        assert_eq!(a.meet(&a_perp).rank(), 0);
        // a ∨ a⊥ = 1
        assert_eq!(a.join(&a_perp).rank(), 3);
    }

    #[test]
    fn test_orthomodularity() {
        let a = OrthomodularElement::new(vec![true, false, false]);
        let b = OrthomodularElement::new(vec![true, true, false]);
        assert!(a.check_orthomodularity(&b));
    }
}
