//! # L189 — Object Classifier
//!
//! The object classifier in an ∞-topos X is an object U such that
//! maps X → U classify objects of X_{/X} (fibrations over X).
//! This is the ∞-categorical analogue of the subobject classifier in a 1-topos.
//!
//! ## Tower bridges
//! ```text
//! down → L186 (∞-topoi: object classifier is a defining feature)
//! up   → L200 (univalence: the universe is an object classifier)
//! ```

use serde::{Deserialize, Serialize};

/// The object classifier universe.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ObjectClassifier {
    pub name: String,
    /// Universe level (for stratified universes).
    pub level: usize,
    /// Whether this universe is univalent.
    pub univalent: bool,
}

/// A classified fibration: a map classified by a map into the universe.
#[derive(Debug, Clone)]
pub struct ClassifiedFibration {
    pub base_name: String,
    pub fiber_dim: usize,
    pub classifying_map: String,
}

impl ObjectClassifier {
    /// The universe U_n at level n.
    pub fn universe(n: usize) -> Self {
        Self {
            name: format!("U_{}", n),
            level: n,
            univalent: true,
        }
    }

    /// Classify a fibration: given a map f: E → B, produce the
    /// classifying map φ: B → U such that E ≃ φ*(U~).
    pub fn classify(&self, base: &str, fiber_dim: usize) -> ClassifiedFibration {
        ClassifiedFibration {
            base_name: base.to_string(),
            fiber_dim,
            classifying_map: format!("φ: {} → {}", base, self.name),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_universe_creation() {
        let u = ObjectClassifier::universe(0);
        assert!(u.univalent);
        assert_eq!(u.level, 0);
    }
}
