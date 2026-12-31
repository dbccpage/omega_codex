//! # Morphism — The Universal Arrow
//!
//! `f : A → B` — a structure-preserving map between objects.
//!
//! Three axioms (with composition from `composition.rs`):
//! 1. Typing:        f : A → B has exactly one source and one target
//! 2. Identity:      id_A : A → A exists for every object A
//! 3. Composition:   f : A → B, g : B → C ⟹ g ∘ f : A → C
//!
//! Everything in the Tower is a morphism:
//! - A Lambda is a morphism:  `State_before → State_after`
//! - A prompt is a morphism:  `TaskDescription → LLMOutput`
//! - A pipeline is composition: `f₃ ∘ f₂ ∘ f₁`
//!
//! The Lambda layer (l161/structcat.rs) builds the typed, fallible
//! version (`Morphism<A,B>`) on top of this ground-level definition.

use std::fmt;

// ─── Morphism Kind ───────────────────────────────────────────────────

/// Classification of an arrow. Metadata — does not affect composition laws.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ArrowKind {
    /// Identity morphism: id_A
    Identity,
    /// Atomic arrow: a single primitive operation
    Atom,
    /// Composed arrow: g ∘ f
    Composite,
    /// Isomorphism: invertible arrow with an explicit inverse
    Iso,
}

// ─── Arrow ───────────────────────────────────────────────────────────

/// A morphism (arrow) in a category: `source → target`.
///
/// This is the ontology-level record. It carries no behavior —
/// behavior lives in the Lambda layer as `Morphism<A,B>::apply`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Arrow {
    pub name: String,
    pub source: String,
    pub target: String,
    pub kind: ArrowKind,
    /// Composition depth: 0 for atoms and identities, n for n-fold composites.
    pub depth: u32,
}

impl Arrow {
    pub fn new(name: &str, source: &str, target: &str) -> Self {
        Self {
            name: name.into(),
            source: source.into(),
            target: target.into(),
            kind: ArrowKind::Atom,
            depth: 0,
        }
    }

    pub fn identity(object: &str) -> Self {
        Self {
            name: format!("id_{}", object),
            source: object.into(),
            target: object.into(),
            kind: ArrowKind::Identity,
            depth: 0,
        }
    }

    /// Compose `self` with `other`: `other ∘ self`.
    /// Returns `None` on type mismatch (`self.target ≠ other.source`).
    pub fn compose(&self, other: &Arrow) -> Option<Arrow> {
        if self.target != other.source {
            return None;
        }
        Some(Arrow {
            name: format!("{}∘{}", other.name, self.name),
            source: self.source.clone(),
            target: other.target.clone(),
            kind: ArrowKind::Composite,
            depth: self.depth.max(other.depth) + 1,
        })
    }

    /// Is this an identity arrow?
    pub fn is_identity(&self) -> bool {
        self.kind == ArrowKind::Identity
    }

    /// Is this an endomorphism (source = target)?
    pub fn is_endo(&self) -> bool {
        self.source == self.target
    }
}

impl fmt::Display for Arrow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} → {}", self.name, self.source, self.target)
    }
}

// ─── Morphism trait (ontology level) ─────────────────────────────────

/// The minimal morphism contract: anything that has a source, target, and
/// can be described as an arrow.
///
/// The Lambda layer's `Morphism<A,B>` (l161) extends this with typed
/// `apply` and runtime metadata.
pub trait HasArrow {
    fn arrow(&self) -> &Arrow;

    fn source(&self) -> &str {
        &self.arrow().source
    }
    fn target(&self) -> &str {
        &self.arrow().target
    }
    fn is_identity(&self) -> bool {
        self.arrow().is_identity()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_arrow_compose() {
        let f = Arrow::new("f", "A", "B");
        let g = Arrow::new("g", "B", "C");
        let gf = f.compose(&g).unwrap();
        assert_eq!(gf.source, "A");
        assert_eq!(gf.target, "C");
        assert_eq!(gf.kind, ArrowKind::Composite);
        assert_eq!(gf.depth, 1);
    }

    #[test]
    fn test_arrow_type_mismatch() {
        let f = Arrow::new("f", "A", "B");
        let h = Arrow::new("h", "C", "D");
        assert!(f.compose(&h).is_none());
    }

    #[test]
    fn test_identity_left() {
        let id = Arrow::identity("A");
        let f = Arrow::new("f", "A", "B");
        let composed = id.compose(&f).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "B");
    }

    #[test]
    fn test_identity_right() {
        let f = Arrow::new("f", "A", "B");
        let id = Arrow::identity("B");
        let composed = f.compose(&id).unwrap();
        assert_eq!(composed.source, "A");
        assert_eq!(composed.target, "B");
    }

    #[test]
    fn test_associativity() {
        let f = Arrow::new("f", "A", "B");
        let g = Arrow::new("g", "B", "C");
        let h = Arrow::new("h", "C", "D");

        // (h ∘ g) ∘ f
        let hg = g.compose(&h).unwrap();
        let hg_f = f.compose(&hg).unwrap();

        // h ∘ (g ∘ f)
        let gf = f.compose(&g).unwrap();
        let h_gf = gf.compose(&h).unwrap();

        // Same source and target
        assert_eq!(hg_f.source, h_gf.source);
        assert_eq!(hg_f.target, h_gf.target);
    }

    #[test]
    fn test_endo_detection() {
        let endo = Arrow::new("twist", "V", "V");
        assert!(endo.is_endo());
        let non_endo = Arrow::new("f", "A", "B");
        assert!(!non_endo.is_endo());
    }

    #[test]
    fn test_display() {
        let f = Arrow::new("f", "A", "B");
        assert_eq!(format!("{}", f), "f: A → B");
    }
}
