//! --- yaml
//! title: Meta 40
//! file_name: meta_40.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-40: Object Classifier (∞-Subobject Classifier)
//!
//! In an ∞-topos, the subobject classifier Ω is replaced by the
//! object classifier: a universal fibration that classifies
//! all objects up to equivalence.
//!
//! In Lurie's framework, an ∞-topos has an object classifier
//! that internalizes "the type of all types" (up to size).
//!
//! As a compression operator: the object classifier compresses
//! "all possible types in the universe" into a single universal bundle.
//! Its ℓ¹ cost is the size of the universe.

use crate::ascent::theory::metas::meta_10::anomalon::{
    Anomalon, CoreOperator, HardenedLambda, MorphismError, OmegaVerdict, StructuralGenerator, Term,
};

/// A universe level (à la HoTT / Lurie).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UniverseLevel(pub usize);

/// The object classifier: classifies objects up to a universe level.
#[derive(Clone, Debug)]
pub struct ObjectClassifier {
    pub universe: UniverseLevel,
    /// Number of types classified at this level.
    pub type_count: usize,
    /// ℓ¹ cost: proportional to universe size.
    pub l1_cost: f64,
}

impl ObjectClassifier {
    /// The first universe: U₀.
    pub fn base() -> Self {
        ObjectClassifier {
            universe: UniverseLevel(0),
            type_count: 1,
            l1_cost: 1.0,
        }
    }

    /// Lift to the next universe level.
    pub fn lift(&self) -> Self {
        ObjectClassifier {
            universe: UniverseLevel(self.universe.0 + 1),
            type_count: self.type_count * 2, // exponential growth
            l1_cost: self.l1_cost * 2.0,
        }
    }

    /// Is this universe large enough to classify n types?
    pub fn classifies(&self, n: usize) -> bool {
        self.type_count >= n
    }

    /// The Anomalon object classifier: universe level = Meta count.
    pub fn anomalon_classifier(meta_level: usize) -> Self {
        ObjectClassifier {
            universe: UniverseLevel(meta_level),
            type_count: 1 << meta_level.min(20), // 2^level, capped
            l1_cost: meta_level as f64,
        }
    }
}

/// Compression operator: what universe level is needed?
pub struct ObjectClassifierOperator;

impl Anomalon for ObjectClassifierOperator {
    type Input = usize; // number of types to classify
    type Output = UniverseLevel;

    fn call(&self, input: usize) -> Result<UniverseLevel, MorphismError> {
        // Find smallest universe level that classifies input types.
        let mut level = 0;
        let mut capacity = 1;
        loop {
            if !(capacity < input) {
                break;
            }
            {
                level += 1;
                capacity *= 2;
            }
        }
        Ok(UniverseLevel(level))
    }
    fn to_term(&self) -> Term {
        Term::Prim {
            name: "ObjectClassifierOperator".into(),
            lambda_id: Some("META-40".into()),
        }
    }
    fn generators(&self) -> Vec<StructuralGenerator> {
        vec![StructuralGenerator::Core(CoreOperator::Measure)]
    }
    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Diamond
    }
    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let t = self.to_term();
        let h = t.structural_hash();
        Ok(HardenedLambda {
            lambda_id: "META-40".into(),
            term_hash: h,
            eff_score: 1.0,
            term: Term::Hardened {
                inner: Box::new(t),
                hash: h,
            },
            tier: 0,
        })
    }
    fn name(&self) -> &str {
        "ObjectClassifierOperator"
    }
    fn lambda_id(&self) -> Option<&str> {
        Some("META-40")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_base_universe() {
        let u0 = ObjectClassifier::base();
        assert!(u0.classifies(1));
        assert!(!u0.classifies(2));
    }

    #[test]
    fn test_lift_doubles() {
        let u1 = ObjectClassifier::base().lift();
        assert!(u1.classifies(2));
        assert_eq!(u1.universe, UniverseLevel(1));
    }

    #[test]
    fn test_minimum_universe() {
        let op = ObjectClassifierOperator;
        assert_eq!(op.call(1).unwrap(), UniverseLevel(0));
        assert_eq!(op.call(8).unwrap(), UniverseLevel(3));
    }
}
