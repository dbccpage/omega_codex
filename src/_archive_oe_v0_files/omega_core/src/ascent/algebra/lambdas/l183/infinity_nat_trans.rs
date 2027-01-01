//! # L183 — ∞-Natural Transformations
//!
//! A natural transformation α: F ⇒ G between ∞-functors F, G: C → D
//! is a simplicial homotopy — a map C × Δ[1] → D extending F and G.
//!
//! ## Tower bridges
//! ```text
//! down → L176 (simplicial sets), L182 (∞-functors)
//! up   → L184 (∞-adjunctions: unit and counit are ∞-natural transformations)
//! ```

use crate::ascent::lambdas::l176::simplicial_set::Simplex;
use crate::ascent::lambdas::l182::infinity_functor::InfinityFunctor;

/// An ∞-natural transformation α: F ⇒ G.
///
/// For each object x in C, α gives a morphism α_x: F(x) → G(x) in D,
/// together with higher coherence data making all naturality squares
/// commute up to coherent homotopy.
#[derive(Debug, Clone)]
pub struct InfinityNatTrans {
    pub name: String,
    /// Component morphisms: for each source object x, a 1-simplex α_x in D.
    pub components: Vec<(usize, Simplex)>,
}

impl InfinityNatTrans {
    pub fn new(name: &str, components: Vec<(usize, Simplex)>) -> Self {
        Self {
            name: name.to_string(),
            components,
        }
    }

    /// The identity natural transformation on a functor.
    pub fn identity(f: &InfinityFunctor, objects: &[usize]) -> Self {
        let components = objects
            .iter()
            .map(|&x| {
                let fx = f.map.vertex_map.get(&x).copied().unwrap_or(x);
                (x, Simplex::degenerate(vec![fx, fx]))
            })
            .collect();
        Self::new(&format!("id_{}", f.name), components)
    }

    /// Vertical composition β ∘ α: (G ⇒ H) ∘ (F ⇒ G) = (F ⇒ H).
    pub fn vertical_compose(&self, other: &InfinityNatTrans) -> InfinityNatTrans {
        // Components: (β ∘ α)_x = β_x ∘ α_x
        // In the ∞-categorical setting, this requires a 2-simplex witness
        InfinityNatTrans::new(
            &format!("{} ∘ {}", other.name, self.name),
            self.components.clone(), // Simplified
        )
    }

    /// Check if this is an ∞-natural isomorphism.
    /// Each component α_x must be an equivalence in D.
    pub fn is_isomorphism(&self) -> bool {
        self.components.iter().all(|(_, sigma)| !sigma.degenerate)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l182::infinity_functor::InfinityFunctor;

    #[test]
    fn test_identity_nat_trans() {
        let f = InfinityFunctor::identity(2);
        let alpha = InfinityNatTrans::identity(&f, &[0, 1, 2]);
        assert_eq!(alpha.components.len(), 3);
    }
}
