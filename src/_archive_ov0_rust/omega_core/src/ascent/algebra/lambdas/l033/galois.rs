//! --- yaml
//! title: galois
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Galois Theory
//! substrate: Rust
//! ---
//! # L033 — Galois Theory
//!
//! Field extensions and their automorphism groups (Galois groups).
//! Bridges polynomial algebra to group theory.
//! The fundamental theorem: lattice of subfields ↔ lattice of subgroups.
//! Used in the Tower for: symmetry breaking (l097), descent (l165).
//!
//! Tower bridges:
//!   down → l004 (sign = Z₂, the simplest Galois group), l034 (commutative algebra)
//!   up   → l035 (symmetry groups), l165 (Galois descent)

/// A Galois group element: a field automorphism σ: K → K fixing the base field F.
/// Represented as a permutation of the roots of the minimal polynomial.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GaloisElement {
    pub perm: Vec<usize>, // σ(root_i) = root_{perm[i]}
}

impl GaloisElement {
    pub fn identity(n: usize) -> Self {
        Self {
            perm: (0..n).collect(),
        }
    }

    pub fn compose(&self, other: &Self) -> Self {
        Self {
            perm: other.perm.iter().map(|&i| self.perm[i]).collect(),
        }
    }

    pub fn order(&self) -> usize {
        let mut g = self.clone();
        let id = Self::identity(self.perm.len());
        for n in 1..=self.perm.len() {
            if g == id {
                return n;
            }
            g = g.compose(self);
        }
        self.perm.len()
    }
}

/// The Galois group Gal(K/F) as a collection of automorphisms.
#[derive(Debug)]
pub struct GaloisGroup(pub Vec<GaloisElement>);

impl GaloisGroup {
    pub fn order(&self) -> usize {
        self.0.len()
    }

    /// Is the group abelian? (i.e., is the extension K/F abelian?)
    pub fn is_abelian(&self) -> bool {
        for g in &self.0 {
            for h in &self.0 {
                if g.compose(h) != h.compose(g) {
                    return false;
                }
            }
        }
        true
    }

    /// Galois correspondence: subgroups ↔ intermediate fields.
    /// Returns the list of element orders (approximates subgroup structure).
    pub fn element_orders(&self) -> Vec<usize> {
        self.0.iter().map(|g| g.order()).collect()
    }
}

/// Minimal polynomial of √2 over ℚ: x² - 2 = 0.
/// Galois group = ℤ/2 = {id, conjugation}.
pub fn galois_group_sqrt2() -> GaloisGroup {
    GaloisGroup(vec![
        GaloisElement { perm: vec![0, 1] }, // id: √2 ↦ √2, -√2 ↦ -√2
        GaloisElement { perm: vec![1, 0] }, // σ: √2 ↦ -√2 (complex conjugation)
    ])
}

/// Fixed field of a subgroup: the set of elements fixed by all σ in H.
/// Represented as the index of the fixed subfield in the tower F ⊂ E^H ⊂ K.
pub fn fixed_field_degree(group_order: usize, subgroup_order: usize) -> usize {
    group_order / subgroup_order // [K:E^H] = |H| by Galois correspondence
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_galois_group_sqrt2() {
        let g = galois_group_sqrt2();
        assert_eq!(g.order(), 2);
        assert!(g.is_abelian()); // ℤ/2 is abelian
    }

    #[test]
    fn test_element_order() {
        let sigma = GaloisElement { perm: vec![1, 0] }; // transposition, order 2
        assert_eq!(sigma.order(), 2);
        let id = GaloisElement::identity(3);
        assert_eq!(id.order(), 1);
    }

    #[test]
    fn test_galois_correspondence() {
        // Gal(ℚ(√2,√3)/ℚ) ≅ ℤ/2 × ℤ/2, order 4
        // Subgroup of order 2 → degree 4/2 = 2 intermediate field
        assert_eq!(fixed_field_degree(4, 2), 2);
    }
}
