//! --- yaml
//! title: Meta 28
//! file_name: meta_28.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-28: Category — Objects, Morphisms, Composition, Identity
//!
//! The first algebraic structure. A category C consists of:
//! - A collection Ob(C) of objects
//! - For each pair (A,B), a set Hom(A,B) of morphisms
//! - Composition: f ∘ g (associative)
//! - Identity: id_A for each object A
//!
//! As a compression operator: Category compresses raw data into
//! typed objects with named relationships between them.

use crate::ascent::theory::metas::meta_10::anomalon::{
    Anomalon, CoreOperator, HardenedLambda, MorphismError, OmegaVerdict, StructuralGenerator, Term,
};
use std::collections::HashMap;

/// An object in a category.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Obj(pub String);

/// A morphism f: A → B.
#[derive(Clone, Debug)]
pub struct Mor {
    pub name: String,
    pub source: Obj,
    pub target: Obj,
}

/// A category: objects + morphisms + composition law.
#[derive(Clone, Debug)]
pub struct Category {
    pub name: String,
    pub objects: Vec<Obj>,
    pub morphisms: Vec<Mor>,
    /// Composition table: (f_name, g_name) → h_name where h = g ∘ f.
    pub composition: HashMap<(String, String), String>,
}

impl Category {
    /// Create an empty category.
    pub fn empty(name: &str) -> Self {
        Category {
            name: name.into(),
            objects: vec![],
            morphisms: vec![],
            composition: HashMap::new(),
        }
    }

    /// Add an object.
    pub fn add_object(&mut self, obj: Obj) {
        self.objects.push(obj);
    }

    /// Add a morphism.
    pub fn add_morphism(&mut self, mor: Mor) {
        self.morphisms.push(mor);
    }

    /// Get the identity morphism for an object.
    pub fn identity(obj: &Obj) -> Mor {
        Mor {
            name: format!("id_{}", obj.0),
            source: obj.clone(),
            target: obj.clone(),
        }
    }

    /// Compose two morphisms: g ∘ f (f first, then g).
    pub fn compose(&self, f: &Mor, g: &Mor) -> Result<Mor, MorphismError> {
        if f.target != g.source {
            return Err(MorphismError::CompositionError(format!(
                "cannot compose {} → {} with {} → {}",
                f.source.0, f.target.0, g.source.0, g.target.0
            )));
        }
        let name = self
            .composition
            .get(&(f.name.clone(), g.name.clone()))
            .cloned()
            .unwrap_or_else(|| format!("{}∘{}", g.name, f.name));
        Ok(Mor {
            name,
            source: f.source.clone(),
            target: g.target.clone(),
        })
    }

    /// Count: |Ob(C)|.
    pub fn object_count(&self) -> usize {
        self.objects.len()
    }

    /// Count: |Mor(C)|.
    pub fn morphism_count(&self) -> usize {
        self.morphisms.len()
    }
}

/// Compression operator: collapse input into a Category summary.
pub struct CategoryOperator;

impl Anomalon for CategoryOperator {
    type Input = Category;
    type Output = (usize, usize); // (|Ob|, |Mor|)

    fn call(&self, input: Category) -> Result<(usize, usize), MorphismError> {
        Ok((input.object_count(), input.morphism_count()))
    }
    fn to_term(&self) -> Term {
        Term::Prim {
            name: "CategoryOperator".into(),
            lambda_id: Some("META-28".into()),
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
            lambda_id: "META-28".into(),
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
        "CategoryOperator"
    }
    fn lambda_id(&self) -> Option<&str> {
        Some("META-28")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_law() {
        let a = Obj("A".into());
        let id_a = Category::identity(&a);
        assert_eq!(id_a.source, id_a.target);
    }

    #[test]
    fn test_composition() {
        let cat = Category::empty("C");
        let f = Mor {
            name: "f".into(),
            source: Obj("A".into()),
            target: Obj("B".into()),
        };
        let g = Mor {
            name: "g".into(),
            source: Obj("B".into()),
            target: Obj("C".into()),
        };
        let h = cat.compose(&f, &g).unwrap();
        assert_eq!(h.source, Obj("A".into()));
        assert_eq!(h.target, Obj("C".into()));
    }

    #[test]
    fn test_composition_fails_on_mismatch() {
        let cat = Category::empty("C");
        let f = Mor {
            name: "f".into(),
            source: Obj("A".into()),
            target: Obj("B".into()),
        };
        let g = Mor {
            name: "g".into(),
            source: Obj("C".into()),
            target: Obj("D".into()),
        };
        assert!(cat.compose(&f, &g).is_err());
    }
}
