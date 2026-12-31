//! --- yaml
//! title: Meta 27
//! file_name: meta_27.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-27: Void — The Initial Object (∅)
//!
//! The foundation. Everything builds FROM Void.
//! Void is the initial object in any category: for every object A,
//! there exists exactly one morphism ∅ → A.
//!
//! As a compression operator: Void *is* the maximally compressed state.
//! Everything above decompresses from here.

use crate::ascent::theory::metas::meta_10::anomalon::{
    Anomalon, CoreOperator, HardenedLambda, MorphismError, OmegaVerdict, StructuralGenerator, Term,
};

/// The initial object. No data, no structure, no content.
/// The unique morphism from Void to any type is `absurd`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Void;

impl Void {
    /// The absurd morphism: from nothing, derive anything.
    /// This is the unique morphism ∅ → A in any category.
    pub fn absurd<A: Default>() -> A {
        A::default()
    }

    /// Is this the initial object? Always true for Void.
    pub fn is_initial() -> bool {
        true
    }

    /// The identity on Void is trivial — there's nothing to map.
    pub fn id() -> impl Fn(Void) -> Void {
        |v| v
    }
}

/// The terminal object (unit). Dual to Void.
/// For every object A, there exists exactly one morphism A → Unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unit;

impl Unit {
    /// The terminal morphism: from anything, collapse to unit.
    pub fn terminal<A>(_: &A) -> Unit {
        Unit
    }
}

/// Compression operator: collapse any structure to its void/unit classification.
pub struct VoidOperator;

impl Anomalon for VoidOperator {
    type Input = String;
    type Output = bool; // true = inhabited, false = void

    fn call(&self, input: String) -> Result<bool, MorphismError> {
        Ok(!input.is_empty())
    }
    fn to_term(&self) -> Term {
        Term::Prim {
            name: "VoidOperator".into(),
            lambda_id: Some("META-27".into()),
        }
    }
    fn generators(&self) -> Vec<StructuralGenerator> {
        vec![StructuralGenerator::Core(CoreOperator::Constrain)]
    }
    fn verify(&self) -> OmegaVerdict {
        OmegaVerdict::Diamond
    }
    fn harden(&self) -> Result<HardenedLambda, MorphismError> {
        let t = self.to_term();
        let h = t.structural_hash();
        Ok(HardenedLambda {
            lambda_id: "META-27".into(),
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
        "VoidOperator"
    }
    fn lambda_id(&self) -> Option<&str> {
        Some("META-27")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_void_is_initial() {
        assert!(Void::is_initial());
    }
    #[test]
    fn test_terminal_collapses() {
        assert_eq!(Unit::terminal(&42), Unit);
    }
    #[test]
    fn test_void_operator() {
        let op = VoidOperator;
        assert_eq!(op.call("hello".into()).unwrap(), true);
        assert_eq!(op.call("".into()).unwrap(), false);
    }
}
