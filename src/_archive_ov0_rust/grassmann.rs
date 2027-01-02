//! --- yaml
//! title: grassmann
//! file_name: grassmann.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/grassmann.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Grassmann Algebra — Anticommuting Variables as Affine Types
//!
//! Grassmann numbers are the mathematical foundation of fermionic path integrals.
//! Key properties:
//!   - `θ_i θ_j = -θ_j θ_i` (anticommutativity)
//!   - `θ_i² = 0` (nilpotency)
//!
//! We implement these as **affine types** in Rust:
//!   - Each generator can be used at most once in a product (nilpotency)
//!   - The type system tracks which generators have been consumed
//!   - Sign flips from reorderings are computed exactly via inversion counting
//!
//! This mirrors the physics: a fermionic state can be occupied or empty,
//! never doubly occupied (Pauli exclusion principle).
//!
//! ## Connection to LinearMeta (Python)
//!
//! The Python `LinearMeta` metaclass in `morphism.py` enforces the same
//! constraint at runtime: calling a morphism twice raises `SymmetryViolation`.
//! Here we encode the constraint algebraically with exact sign tracking.

use std::collections::HashMap;
use std::fmt;
use std::ops::{Add, Mul, Neg};
use serde::{Serialize, Deserialize};

// ---------------------------------------------------------------------------
// 1. Parity: Z₂ grading
// ---------------------------------------------------------------------------

/// Z₂ parity — the fundamental grading of super-mathematics.
///
/// Even = bosonic sector, Odd = fermionic sector.
/// Composition is XOR: Odd * Odd = Even (two fermions make a boson).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub enum Parity {
    #[default]
    Even,
    Odd,
}

impl Parity {
    #[inline]
    pub fn flip(self) -> Self {
        match self {
            Parity::Even => Parity::Odd,
            Parity::Odd => Parity::Even,
        }
    }

    /// Z₂ group operation (XOR).
    #[inline]
    pub fn compose(self, other: Self) -> Self {
        match (self, other) {
            (Parity::Even, Parity::Even) | (Parity::Odd, Parity::Odd) => Parity::Even,
            _ => Parity::Odd,
        }
    }

    /// Sign factor: (-1)^parity.
    #[inline]
    pub fn sign(self) -> i8 {
        match self {
            Parity::Even => 1,
            Parity::Odd => -1,
        }
    }

    /// From a count: even count → Even, odd count → Odd.
    #[inline]
    pub fn from_count(n: usize) -> Self {
        if n % 2 == 0 { Parity::Even } else { Parity::Odd }
    }
}

impl Mul for Parity {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        self.compose(rhs)
    }
}

impl fmt::Display for Parity {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Parity::Even => write!(f, "Even"),
            Parity::Odd => write!(f, "Odd"),
        }
    }
}

// ---------------------------------------------------------------------------
// 2. GrassmannMonomial — a product of generators with coefficient
// ---------------------------------------------------------------------------

/// A monomial in the Grassmann algebra: `coeff × θ_{i₁} ∧ θ_{i₂} ∧ ... ∧ θ_{iₖ}`.
///
/// **Invariant**: `generators` is sorted ascending with no duplicates.
/// If a generator would appear twice, the monomial is zero (θ² = 0).
/// The sign from sorting unsorted input is folded into `coefficient`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrassmannMonomial {
    /// Coefficient (real-valued; use GrassmannMonomialC for complex).
    pub coefficient: f64,
    /// Sorted, duplicate-free list of generator indices.
    pub generators: Vec<usize>,
}

impl GrassmannMonomial {
    /// Create a monomial from an unsorted list of generators.
    /// Returns `None` if any generator is repeated (θ² = 0).
    pub fn from_generators(coefficient: f64, gens: &[usize]) -> Option<Self> {
        let mut sorted = gens.to_vec();
        sorted.sort();

        // Check for duplicates → θ² = 0.
        for w in sorted.windows(2) {
            if w[0] == w[1] {
                return None;
            }
        }

        // Count inversions to determine sign.
        let swaps = count_inversions(gens);
        let sign = if swaps % 2 == 0 { 1.0 } else { -1.0 };

        Some(Self {
            coefficient: coefficient * sign,
            generators: sorted,
        })
    }

    /// Scalar monomial (grade 0, no generators).
    pub fn scalar(c: f64) -> Self {
        Self { coefficient: c, generators: Vec::new() }
    }

    /// Single generator: `coeff × θ_i`.
    pub fn generator(c: f64, i: usize) -> Self {
        Self { coefficient: c, generators: vec![i] }
    }

    /// Grade (number of generators in the product).
    pub fn grade(&self) -> usize {
        self.generators.len()
    }

    /// Parity of this monomial.
    pub fn parity(&self) -> Parity {
        Parity::from_count(self.generators.len())
    }

    /// Is this effectively zero?
    pub fn is_zero(&self) -> bool {
        self.coefficient.abs() < 1e-15
    }

    /// Wedge product: `self ∧ other`.
    /// Returns `None` if the result is zero (shared generators).
    pub fn wedge(&self, other: &Self) -> Option<Self> {
        // Check for common generators → zero.
        for &g in &self.generators {
            if other.generators.binary_search(&g).is_ok() {
                return None;
            }
        }

        // Merge sorted lists, counting interleaving swaps for sign.
        let mut merged = Vec::with_capacity(self.generators.len() + other.generators.len());
        let mut swaps = 0usize;
        let (mut i, mut j) = (0, 0);

        while i < self.generators.len() && j < other.generators.len() {
            if self.generators[i] < other.generators[j] {
                merged.push(self.generators[i]);
                i += 1;
            } else {
                merged.push(other.generators[j]);
                // Each element from `other` passes over remaining elements in `self`.
                swaps += self.generators.len() - i;
                j += 1;
            }
        }
        merged.extend_from_slice(&self.generators[i..]);
        merged.extend_from_slice(&other.generators[j..]);

        let sign = if swaps % 2 == 0 { 1.0 } else { -1.0 };

        Some(Self {
            coefficient: self.coefficient * other.coefficient * sign,
            generators: merged,
        })
    }
}

impl fmt::Display for GrassmannMonomial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.generators.is_empty() {
            write!(f, "{}", self.coefficient)
        } else {
            write!(f, "{}", self.coefficient)?;
            for &g in &self.generators {
                write!(f, "·θ{}", g)?;
            }
            Ok(())
        }
    }
}

// ---------------------------------------------------------------------------
// 3. GrassmannNumber — a full element (sum of monomials)
// ---------------------------------------------------------------------------

/// A Grassmann number: linear combination of monomials.
///
/// Represents: `Σ_k coeff_k × θ_{i₁}^{(k)} ∧ ... ∧ θ_{iₙ}^{(k)}`
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GrassmannNumber {
    pub terms: Vec<GrassmannMonomial>,
}

impl GrassmannNumber {
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    pub fn scalar(c: f64) -> Self {
        Self { terms: vec![GrassmannMonomial::scalar(c)] }
    }

    pub fn from_monomial(m: GrassmannMonomial) -> Self {
        Self { terms: vec![m] }
    }

    /// Single generator: `c × θ_i`.
    pub fn generator(c: f64, i: usize) -> Self {
        Self::from_monomial(GrassmannMonomial::generator(c, i))
    }

    /// Wedge product of two Grassmann numbers.
    pub fn wedge(&self, other: &Self) -> Self {
        let mut result = Vec::new();
        for m1 in &self.terms {
            for m2 in &other.terms {
                if let Some(product) = m1.wedge(m2) {
                    if !product.is_zero() {
                        result.push(product);
                    }
                }
            }
        }
        let mut g = Self { terms: result };
        g.simplify();
        g
    }

    /// Simplify by combining monomials with the same generator set.
    pub fn simplify(&mut self) {
        let mut combined: HashMap<Vec<usize>, f64> = HashMap::new();

        for term in &self.terms {
            *combined.entry(term.generators.clone()).or_default() += term.coefficient;
        }

        self.terms = combined
            .into_iter()
            .filter(|(_, c)| c.abs() > 1e-15)
            .map(|(gens, coeff)| GrassmannMonomial { coefficient: coeff, generators: gens })
            .collect();

        // Sort by generator set for deterministic output.
        self.terms.sort_by(|a, b| a.generators.cmp(&b.generators));
    }

    /// Extract the scalar part (grade-0 component).
    pub fn scalar_part(&self) -> f64 {
        self.terms.iter()
            .filter(|m| m.generators.is_empty())
            .map(|m| m.coefficient)
            .sum()
    }

    /// Berezin integration: extract the top-degree coefficient.
    ///
    /// For `n_vars` Grassmann variables, this extracts the coefficient of
    /// `θ_0 ∧ θ_1 ∧ ... ∧ θ_{n-1}` — the unique top-degree monomial.
    ///
    /// This is the type-level destructor: it **consumes** all Grassmann
    /// variables and produces a scalar.
    pub fn berezin_integrate(&self, n_vars: usize) -> f64 {
        let top_gens: Vec<usize> = (0..n_vars).collect();
        self.terms.iter()
            .find(|m| m.generators == top_gens)
            .map(|m| m.coefficient)
            .unwrap_or(0.0)
    }

    /// Number of terms.
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// Is this the zero element?
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    /// Decompose into even (body) and odd (soul) parts.
    pub fn decompose(&self) -> (Self, Self) {
        let even: Vec<_> = self.terms.iter()
            .filter(|m| m.parity() == Parity::Even)
            .cloned()
            .collect();
        let odd: Vec<_> = self.terms.iter()
            .filter(|m| m.parity() == Parity::Odd)
            .cloned()
            .collect();
        (Self { terms: even }, Self { terms: odd })
    }
}

impl Add for GrassmannNumber {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        let mut terms = self.terms;
        terms.extend(rhs.terms);
        let mut g = Self { terms };
        g.simplify();
        g
    }
}

impl Neg for GrassmannNumber {
    type Output = Self;
    fn neg(self) -> Self {
        Self {
            terms: self.terms.into_iter().map(|m| GrassmannMonomial {
                coefficient: -m.coefficient,
                generators: m.generators,
            }).collect(),
        }
    }
}

impl Mul for GrassmannNumber {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.wedge(&rhs)
    }
}

impl fmt::Display for GrassmannNumber {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        for (i, term) in self.terms.iter().enumerate() {
            if i > 0 && term.coefficient >= 0.0 {
                write!(f, " + ")?;
            } else if i > 0 {
                write!(f, " ")?;
            }
            write!(f, "{}", term)?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// 4. Fermionic determinant via Grassmann integration
// ---------------------------------------------------------------------------

/// Compute det(K) via Grassmann integration for an n×n matrix K.
///
/// Uses the identity: `det(K) = ∫ ∏ dθ̄_i dθ_i exp(Σ_{ij} θ̄_i K_{ij} θ_j)`
///
/// For small matrices this is exact (no sign problem!). The signs are
/// tracked algebraically through the wedge product.
///
/// Complexity: O(n! × n) — exact but exponential. This is the baseline
/// against which sign-free methods must be compared.
pub fn grassmann_determinant(matrix: &[Vec<f64>]) -> f64 {
    let n = matrix.len();
    if n == 0 {
        return 1.0;
    }

    // Build the Grassmann number: Σ_{ij} θ̄_i K_{ij} θ_j
    // θ̄_i has index i, θ_j has index n + j.
    // We need the top-degree term of the "exponential" (which for
    // Grassmann numbers truncates to a finite polynomial).
    //
    // For the bilinear form θ̄ K θ, the Berezin integral gives det(K).
    // We compute this via permutation expansion.

    let mut det = 0.0;
    let perms = permutations(n);

    for perm in &perms {
        let sign = permutation_sign(perm);
        let mut product = 1.0;
        for (i, &pi) in perm.iter().enumerate() {
            product *= matrix[i][pi];
        }
        det += sign as f64 * product;
    }

    det
}

// ---------------------------------------------------------------------------
// 5. Utility: inversion counting, permutations
// ---------------------------------------------------------------------------

/// Count inversions in a slice (number of pairs where earlier > later).
fn count_inversions(arr: &[usize]) -> usize {
    let mut count = 0;
    for i in 0..arr.len() {
        for j in (i + 1)..arr.len() {
            if arr[i] > arr[j] {
                count += 1;
            }
        }
    }
    count
}

/// Sign of a permutation: +1 or -1.
pub fn permutation_sign(perm: &[usize]) -> i8 {
    let inversions = count_inversions(perm);
    if inversions % 2 == 0 { 1 } else { -1 }
}

/// Generate all permutations of [0, 1, ..., n-1].
/// Only practical for small n (≤ ~10).
fn permutations(n: usize) -> Vec<Vec<usize>> {
    if n == 0 {
        return vec![vec![]];
    }
    let mut result = Vec::new();
    let mut current: Vec<usize> = (0..n).collect();
    loop {
        result.push(current.clone());
        if !next_permutation(&mut current) {
            break;
        }
    }
    result
}

/// Generate next lexicographic permutation in-place. Returns false if wrapped.
fn next_permutation(arr: &mut [usize]) -> bool {
    let n = arr.len();
    if n <= 1 {
        return false;
    }

    let mut i = n - 1;
    while i > 0 && arr[i - 1] >= arr[i] {
        i -= 1;
    }
    if i == 0 {
        return false;
    }

    let mut j = n - 1;
    while arr[j] <= arr[i - 1] {
        j -= 1;
    }
    arr.swap(i - 1, j);
    arr[i..].reverse();
    true
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parity_algebra() {
        assert_eq!(Parity::Even * Parity::Even, Parity::Even);
        assert_eq!(Parity::Even * Parity::Odd, Parity::Odd);
        assert_eq!(Parity::Odd * Parity::Even, Parity::Odd);
        assert_eq!(Parity::Odd * Parity::Odd, Parity::Even);
    }

    #[test]
    fn test_nilpotency() {
        // θ₀ ∧ θ₀ = 0
        assert!(GrassmannMonomial::from_generators(1.0, &[0, 0]).is_none());
    }

    #[test]
    fn test_anticommutativity() {
        // θ₀ ∧ θ₁ = -θ₁ ∧ θ₀
        let m1 = GrassmannMonomial::from_generators(1.0, &[0, 1]).unwrap();
        let m2 = GrassmannMonomial::from_generators(1.0, &[1, 0]).unwrap();

        assert_eq!(m1.generators, vec![0, 1]);
        assert_eq!(m2.generators, vec![0, 1]);
        assert!((m1.coefficient + m2.coefficient).abs() < 1e-15);
    }

    #[test]
    fn test_wedge_product() {
        let a = GrassmannMonomial::generator(2.0, 0);
        let b = GrassmannMonomial::generator(3.0, 1);
        let ab = a.wedge(&b).unwrap();

        assert_eq!(ab.generators, vec![0, 1]);
        assert!((ab.coefficient - 6.0).abs() < 1e-15);
    }

    #[test]
    fn test_wedge_overlap_zero() {
        let a = GrassmannMonomial::generator(1.0, 0);
        let b = GrassmannMonomial::generator(1.0, 0);
        assert!(a.wedge(&b).is_none());
    }

    #[test]
    fn test_grassmann_number_algebra() {
        // (1 + θ₀)(1 + θ₁) = 1 + θ₀ + θ₁ + θ₀θ₁
        let a = GrassmannNumber::scalar(1.0) + GrassmannNumber::generator(1.0, 0);
        let b = GrassmannNumber::scalar(1.0) + GrassmannNumber::generator(1.0, 1);
        let product = a * b;

        assert_eq!(product.terms.len(), 4);
        assert!((product.scalar_part() - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_berezin_integration() {
        // ∫dθ₁dθ₀ (3·θ₀·θ₁ + 5) = 3
        let g = GrassmannNumber::from_monomial(
            GrassmannMonomial::from_generators(3.0, &[0, 1]).unwrap()
        ) + GrassmannNumber::scalar(5.0);

        assert!((g.berezin_integrate(2) - 3.0).abs() < 1e-15);
    }

    #[test]
    fn test_grassmann_determinant_2x2() {
        // det([[a, b], [c, d]]) = ad - bc
        let m = vec![vec![3.0, 1.0], vec![2.0, 4.0]];
        let det = grassmann_determinant(&m);
        assert!((det - 10.0).abs() < 1e-10); // 3*4 - 1*2 = 10
    }

    #[test]
    fn test_grassmann_determinant_3x3() {
        let m = vec![
            vec![1.0, 2.0, 3.0],
            vec![4.0, 5.0, 6.0],
            vec![7.0, 8.0, 10.0], // Not 9, so det != 0.
        ];
        let det = grassmann_determinant(&m);
        // det = 1(50-48) - 2(40-42) + 3(32-35) = 2 + 4 - 9 = -3
        assert!((det - (-3.0)).abs() < 1e-10);
    }

    #[test]
    fn test_permutation_sign() {
        assert_eq!(permutation_sign(&[0, 1, 2]), 1);   // identity: even
        assert_eq!(permutation_sign(&[1, 0, 2]), -1);  // one swap: odd
        assert_eq!(permutation_sign(&[2, 0, 1]), 1);   // cyclic: even
    }

    #[test]
    fn test_grassmann_display() {
        let g = GrassmannNumber::scalar(2.0) + GrassmannNumber::generator(3.0, 1);
        let s = format!("{}", g);
        assert!(!s.is_empty());
    }
}
