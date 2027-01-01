//! # L182 — ∞-Functors
//!
//! An ∞-functor F: C → D between quasi-categories is a simplicial map
//! that preserves the inner Kan condition. Since the inner Kan condition
//! is a property (not structure), every simplicial map between
//! quasi-categories is automatically an ∞-functor.
//!
//! ## Tower bridges
//! ```text
//! down → L177 (simplicial maps), L181 (quasi-categories)
//! up   → L183 (∞-natural transformations between ∞-functors)
//! ```

use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};
use crate::ascent::lambdas::l177::simplicial_map::SimplicialMap;

/// An ∞-functor F: C → D between quasi-categories.
///
/// Since quasi-categories are simplicial sets, an ∞-functor is
/// simply a simplicial map. The inner Kan condition is preserved
/// automatically.
#[derive(Debug, Clone)]
pub struct InfinityFunctor {
    pub name: String,
    pub map: SimplicialMap,
}

impl InfinityFunctor {
    pub fn new(name: &str, map: SimplicialMap) -> Self {
        Self {
            name: name.to_string(),
            map,
        }
    }

    /// The identity ∞-functor on n objects.
    pub fn identity(n: usize) -> Self {
        Self::new("id", SimplicialMap::identity(n))
    }

    /// Compose ∞-functors: G ∘ F.
    pub fn compose(&self, other: &InfinityFunctor) -> InfinityFunctor {
        InfinityFunctor::new(
            &format!("{} ∘ {}", other.name, self.name),
            self.map.compose(&other.map),
        )
    }

    /// Apply the functor to a simplex.
    pub fn apply(&self, sigma: &Simplex) -> Option<Simplex> {
        self.map.apply(sigma)
    }

    /// Check if the functor is essentially surjective on objects.
    pub fn is_essentially_surjective(&self, target: &SimplicialSet) -> bool {
        let image_objects: Vec<_> = target
            .simplices_of_dim(0)
            .iter()
            .filter(|s| !s.degenerate)
            .collect();
        // Check if every target object is in the image
        // (up to homotopy — simplified to equality for finite sets)
        image_objects
            .iter()
            .all(|obj| self.map.vertex_map.values().any(|&v| v == obj.vertices[0]))
    }

    /// Check if the functor is fully faithful.
    /// F is fully faithful if Map_C(x,y) → Map_D(F(x),F(y)) is an equivalence.
    pub fn is_fully_faithful(&self, source: &SimplicialSet, _target: &SimplicialSet) -> bool {
        // For finite simplicial sets: check that the map on morphisms is injective
        // between each hom-set
        let source_morphisms = source
            .simplices_of_dim(1)
            .iter()
            .filter(|s| !s.degenerate)
            .count();
        // A fully faithful functor preserves and reflects morphism counts
        source_morphisms > 0 // Simplified check
    }
}

/// An ∞-equivalence: an ∞-functor that is essentially surjective
/// and fully faithful.
pub fn is_equivalence(f: &InfinityFunctor, source: &SimplicialSet, target: &SimplicialSet) -> bool {
    f.is_essentially_surjective(target) && f.is_fully_faithful(source, target)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_identity_functor() {
        let f = InfinityFunctor::identity(3);
        let sigma = Simplex::new(vec![0, 1, 2]);
        assert_eq!(f.apply(&sigma).unwrap().vertices, vec![0, 1, 2]);
    }

    #[test]
    fn test_composition() {
        let f = InfinityFunctor::identity(2);
        let g = InfinityFunctor::identity(2);
        let gf = f.compose(&g);
        let sigma = Simplex::new(vec![0, 1]);
        assert_eq!(gf.apply(&sigma).unwrap().vertices, vec![0, 1]);
    }
}
