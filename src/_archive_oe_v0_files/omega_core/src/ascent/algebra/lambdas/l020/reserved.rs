//! --- yaml
//! title: setlogic
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Set Theory & Logic
//! substrate: Rust
//! ---
//! # L020 — Set Theory & Logic (re-exports)
//!
//! L020 is the Tower entry point for set-theoretic and logical primitives.
//! Type definitions (`Prop`, `Heyting`) live in ontology (they are constants,
//! not composable functors). This module re-exports them for Tower consumers.
//!
//! **Audit note:** Lambdas are composable operators (functors), not struct/enum
//! definitions. `Prop` and `Heyting` moved to `ascent/theory/ontology/heyting.rs`.
//! Finite set operations live in `l020_1/sets.rs`.
//!
//! Tower bridges:
//!   down → nothing (ground)
//!   up   → l003 (ordering = partial order on sets), l021 (topology on sets)

// Type definitions re-exported from ontology (not Lambda content — they are constants, not functors).
pub use crate::ascent::algebra::lambdas::l000_1::heyting::{Heyting, Prop};

// finite sets: EXTRACTED to l020_1/sets.rs (Tower audit repair).
pub use crate::ascent::algebra::lambdas::l020_1::sets::{
    is_subset, power_set, set_diff, set_intersect, set_union,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_prop_de_morgan() {
        // ¬(A ∧ B) ↔ ¬A ∨ ¬B
        let p = |a: bool, b: bool| {
            let a = Prop(a);
            let b = Prop(b);
            a.and(b).not().iff(a.not().or(b.not()))
        };
        assert!(p(true, true).is_true());
        assert!(p(true, false).is_true());
        assert!(p(false, false).is_true());
    }

    #[test]
    fn test_heyting_reexport() {
        // Re-exported from ontology — verify it works through Lambda path
        assert_eq!(Heyting::Diamond.implies(Heyting::Coal), Heyting::Coal);
        assert_eq!(Heyting::Coal.implies(Heyting::Diamond), Heyting::Diamond);
    }

    #[test]
    fn test_power_set_size() {
        assert_eq!(power_set(3).len(), 8); // 2³=8
    }
}
