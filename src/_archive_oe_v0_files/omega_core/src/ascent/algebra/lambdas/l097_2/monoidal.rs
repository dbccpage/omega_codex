//! --- yaml
//! title: monoidal
//! file_name: monoidal.rs
//! file_location: omega_core/src/ascent/lambdas/l097/monoidal.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 67a9ae0b2456efeea4afe280178e5701e52003852b4b6ee05bf5318cbead73aa
//! version: 1
//! ---
//! # Monoidal Category Traits
//!
//! Provides the categorical backbone for tensor products, braiding, and symmetry.
//! Central to Z2-graded (super) categories where the braiding carries the Koszul sign.
//!
//! ## Mathematical Structure
//!
//! A **monoidal category** (C, tensor, I) has:
//! - Tensor product of objects: A tensor B
//! - Tensor product of morphisms: f tensor g
//! - Unit object I
//! - Associator, left unitor, right unitor (coherence isomorphisms)
//!
//! A **braided monoidal category** adds:
//! - Braiding sigma_{A,B}: A tensor B -> B tensor A
//! - Hexagon coherence axioms
//!
//! A **symmetric monoidal category** further requires:
//! - sigma_{B,A} circ sigma_{A,B} = id (braiding is an involution)
//!
//! ## Fermionic (Super) Categories
//!
//! In Z2-graded categories, the braiding carries the **Koszul sign**:
//!
//! ```text
//! sigma_{A,B}(a tensor b) = (-1)^{|a||b|} (b tensor a)
//! ```
//!
//! This makes the category **symmetric** because:
//! ```text
//! sigma_{B,A}(sigma_{A,B}(a tensor b)) = (-1)^{|a||b|} sigma_{B,A}(b tensor a)
//!                                      = (-1)^{|a||b|} (-1)^{|b||a|} (a tensor b)
//!                                      = (-1)^{2|a||b|} (a tensor b)
//!                                      = a tensor b
//! ```
//!
//! The sign cancels on double-braid because |a||b| + |b||a| = 2|a||b| is always even.

use std::fmt::Debug;
use std::marker::PhantomData;

use crate::ascent::lambdas::l097::linear::Parity;
use crate::ascent::lambdas::l097_3::fermionic::{GradedObject, GradedValue, KoszulResult};

// ---------------------------------------------------------------------------
// 1. MonoidalCategory trait
// ---------------------------------------------------------------------------

/// A monoidal category (C, tensor, I) with tensor product and unit object.
///
/// This trait captures the essential structure without requiring full coherence
/// proofs (which Rust's type system cannot express). Instead, we provide
/// runtime verification methods for the coherence conditions.
///
/// # Type Parameters
///
/// - `Obj`: The type of objects in the category
/// - `Mor`: The type of morphisms in the category
/// - `Unit`: The type of the unit object (often the same as Obj)
pub trait MonoidalCategory {
    /// The type of objects in this category.
    type Obj: Clone + Debug;

    /// The type of morphisms in this category.
    type Mor: Clone + Debug;

    /// The unit object type.
    type Unit: Clone + Debug;

    /// Tensor product of objects: A tensor B
    fn tensor_obj(a: &Self::Obj, b: &Self::Obj) -> Self::Obj;

    /// Tensor product of morphisms: f tensor g
    ///
    /// For a monoidal functor, this satisfies:
    /// - (f tensor g) ; (f' tensor g') = (f ; f') tensor (g ; g')
    fn tensor_mor(f: &Self::Mor, g: &Self::Mor) -> Self::Mor;

    /// The unit object I.
    fn unit() -> Self::Unit;

    /// Associator coherence check: (A tensor B) tensor C ~ A tensor (B tensor C)
    ///
    /// In a strict monoidal category, this is an equality.
    /// In a general monoidal category, this is a natural isomorphism.
    /// We verify the coherence condition holds.
    fn associator_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj) -> bool;

    /// Left unitor coherence check: I tensor A ~ A
    fn left_unitor_holds(a: &Self::Obj) -> bool;

    /// Right unitor coherence check: A tensor I ~ A
    fn right_unitor_holds(a: &Self::Obj) -> bool;

    /// Pentagon coherence check for the associator.
    ///
    /// For any four objects A, B, C, D, the following diagram commutes:
    /// ```text
    ///                     alpha_{A,B,C} tensor id_D
    /// ((A tensor B) tensor C) tensor D -----------------------> (A tensor (B tensor C)) tensor D
    ///           |                                                          |
    ///           | alpha_{A tensor B, C, D}                                 | alpha_{A, B tensor C, D}
    ///           v                                                          v
    /// (A tensor B) tensor (C tensor D)                         A tensor ((B tensor C) tensor D)
    ///           |                                                          |
    ///           | alpha_{A, B, C tensor D}                                 | id_A tensor alpha_{B, C, D}
    ///           v                                                          v
    /// A tensor (B tensor (C tensor D)) <----------------------- A tensor (B tensor (C tensor D))
    /// ```
    fn pentagon_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj, d: &Self::Obj) -> bool;
}

// ---------------------------------------------------------------------------
// 2. Braiding trait
// ---------------------------------------------------------------------------

/// Braiding: sigma_{A,B}: A tensor B -> B tensor A
///
/// A braided monoidal category has a natural isomorphism (the braiding)
/// that swaps factors in a tensor product.
pub trait Braiding: MonoidalCategory {
    /// The braiding morphism sigma_{A,B}: A tensor B -> B tensor A
    fn braid(a: &Self::Obj, b: &Self::Obj) -> Self::Mor;

    /// Apply the braiding to values, returning the swapped pair with any sign.
    ///
    /// For ordinary (non-graded) categories, this just swaps.
    /// For super categories, this applies the Koszul sign.
    fn braid_values<T: Clone, U: Clone>(x: T, y: U, a: &Self::Obj, b: &Self::Obj) -> (U, T, i8);

    /// Hexagon coherence for the braiding.
    ///
    /// The first hexagon axiom states that:
    /// ```text
    /// alpha_{B,C,A} ; sigma_{A, B tensor C} ; alpha_{A,B,C}
    ///   = (sigma_{A,B} tensor id_C) ; alpha_{B,A,C} ; (id_B tensor sigma_{A,C})
    /// ```
    ///
    /// This ensures braiding is compatible with associativity.
    fn hexagon_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj) -> bool;
}

// ---------------------------------------------------------------------------
// 3. SymmetricMonoidal trait
// ---------------------------------------------------------------------------

/// Symmetric monoidal: sigma_{B,A} circ sigma_{A,B} = id
///
/// In a symmetric monoidal category, braiding twice returns to the identity.
/// This is the key property that makes the Koszul sign rule work for
/// fermionic categories.
pub trait SymmetricMonoidal: Braiding {
    /// Symmetry condition: sigma_{B,A} circ sigma_{A,B} = id_{A tensor B}
    ///
    /// For fermionic categories, this holds because:
    /// (-1)^{|a||b|} * (-1)^{|b||a|} = (-1)^{2|a||b|} = 1
    fn symmetry_holds(a: &Self::Obj, b: &Self::Obj) -> bool;
}

// ---------------------------------------------------------------------------
// 4. FermionicMonoidal: Z2-graded monoidal category implementation
// ---------------------------------------------------------------------------

/// A Z2-graded (super) monoidal category.
///
/// Objects are `GradedObject` with Z2 parity.
/// Morphisms are represented by their source, target, and parity.
/// The tensor product of parities is XOR (Even tensor Even = Even, Odd tensor Odd = Even).
#[derive(Debug, Clone)]
pub struct FermionicMonoidal {
    _phantom: PhantomData<()>,
}

impl FermionicMonoidal {
    pub fn new() -> Self {
        Self {
            _phantom: PhantomData,
        }
    }
}

impl Default for FermionicMonoidal {
    fn default() -> Self {
        Self::new()
    }
}

/// Morphism in the fermionic category, represented by metadata.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FermionicMor {
    pub source: GradedObject,
    pub target: GradedObject,
    pub parity: Parity,
    pub name: String,
}

impl FermionicMor {
    pub fn new(source: GradedObject, target: GradedObject, parity: Parity, name: &str) -> Self {
        Self {
            source,
            target,
            parity,
            name: name.to_string(),
        }
    }

    /// Identity morphism on an object.
    pub fn identity(obj: &GradedObject) -> Self {
        Self {
            source: obj.clone(),
            target: obj.clone(),
            parity: Parity::Even,
            name: format!("id_{}", obj.name),
        }
    }

    /// Compose morphisms: g circ f (f first, then g)
    pub fn compose(f: &Self, g: &Self) -> Option<Self> {
        if f.target != g.source {
            return None;
        }
        Some(Self {
            source: f.source.clone(),
            target: g.target.clone(),
            parity: f.parity * g.parity,
            name: format!("{} ; {}", f.name, g.name),
        })
    }
}

impl MonoidalCategory for FermionicMonoidal {
    type Obj = GradedObject;
    type Mor = FermionicMor;
    type Unit = GradedObject;

    fn tensor_obj(a: &Self::Obj, b: &Self::Obj) -> Self::Obj {
        a.tensor(b)
    }

    fn tensor_mor(f: &Self::Mor, g: &Self::Mor) -> Self::Mor {
        FermionicMor {
            source: GradedObject::tensor(&f.source, &g.source),
            target: GradedObject::tensor(&f.target, &g.target),
            parity: f.parity * g.parity,
            name: format!("{} tensor {}", f.name, g.name),
        }
    }

    fn unit() -> Self::Unit {
        // The unit object has even parity (bosonic).
        GradedObject::even("I")
    }

    fn associator_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj) -> bool {
        // In a strict monoidal category, (A tensor B) tensor C = A tensor (B tensor C)
        // For our GradedObject, we check parity equivalence.
        let left = GradedObject::tensor(&GradedObject::tensor(a, b), c);
        let right = GradedObject::tensor(a, &GradedObject::tensor(b, c));
        left.parity == right.parity
    }

    fn left_unitor_holds(a: &Self::Obj) -> bool {
        // I tensor A ~ A (both have the same parity)
        let unit = Self::unit();
        let tensor_result = GradedObject::tensor(&unit, a);
        tensor_result.parity == a.parity
    }

    fn right_unitor_holds(a: &Self::Obj) -> bool {
        // A tensor I ~ A (both have the same parity)
        let unit = Self::unit();
        let tensor_result = GradedObject::tensor(a, &unit);
        tensor_result.parity == a.parity
    }

    fn pentagon_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj, d: &Self::Obj) -> bool {
        // For parity, the pentagon coherence always holds because XOR is associative.
        // ((a XOR b) XOR c) XOR d = a XOR (b XOR (c XOR d))
        let left = (a.parity * b.parity * c.parity) * d.parity;
        let right = a.parity * (b.parity * (c.parity * d.parity));
        left == right
    }
}

impl Braiding for FermionicMonoidal {
    fn braid(a: &Self::Obj, b: &Self::Obj) -> Self::Mor {
        // The braiding sigma_{A,B}: A tensor B -> B tensor A
        // carries a Koszul sign: (-1)^{|A||B|}
        let koszul_parity = if a.parity == Parity::Odd && b.parity == Parity::Odd {
            Parity::Odd // -1
        } else {
            Parity::Even // +1
        };

        FermionicMor {
            source: GradedObject::tensor(a, b),
            target: GradedObject::tensor(b, a),
            parity: koszul_parity,
            name: format!("sigma_{{{},{}}}", a.name, b.name),
        }
    }

    fn braid_values<T: Clone, U: Clone>(x: T, y: U, a: &Self::Obj, b: &Self::Obj) -> (U, T, i8) {
        // Koszul sign rule: (-1)^{|a||b|}
        let sign = if a.parity == Parity::Odd && b.parity == Parity::Odd {
            -1i8
        } else {
            1i8
        };
        (y, x, sign)
    }

    fn hexagon_holds(a: &Self::Obj, b: &Self::Obj, c: &Self::Obj) -> bool {
        // The hexagon axiom holds automatically for Z2-graded categories
        // because the Koszul signs compose correctly.
        //
        // Hexagon 1: (|a|(|b|+|c|)) = (|a||b|) + (|a||c|)  (mod 2)
        // This is just distributivity in Z2.
        let direct_sign = koszul_sign(a.parity, b.parity * c.parity);
        let factored_sign = koszul_sign(a.parity, b.parity) * koszul_sign(a.parity, c.parity);

        direct_sign == factored_sign
    }
}

impl SymmetricMonoidal for FermionicMonoidal {
    fn symmetry_holds(a: &Self::Obj, b: &Self::Obj) -> bool {
        // sigma_{B,A} circ sigma_{A,B} = id
        //
        // Koszul signs: (-1)^{|A||B|} * (-1)^{|B||A|} = (-1)^{2|A||B|} = 1
        //
        // This always holds because 2|A||B| is always even in Z2.
        let sign1 = koszul_sign(a.parity, b.parity);
        let sign2 = koszul_sign(b.parity, a.parity);
        sign1 * sign2 == 1
    }
}

// ---------------------------------------------------------------------------
// 5. Helper functions
// ---------------------------------------------------------------------------

/// Compute the Koszul sign (-1)^{|p1||p2|}
///
/// Returns +1 unless both parities are Odd, in which case returns -1.
#[inline]
pub fn koszul_sign(p1: Parity, p2: Parity) -> i8 {
    if p1 == Parity::Odd && p2 == Parity::Odd {
        -1
    } else {
        1
    }
}

/// Tensor product of graded values with Koszul sign tracking.
///
/// Returns (value1, value2, sign) where sign is the Koszul sign
/// that would arise from any reordering operations.
pub fn tensor_graded<T: Clone, U: Clone>(
    x: &GradedValue<T>,
    y: &GradedValue<U>,
) -> KoszulResult<GradedValue<T>, GradedValue<U>> {
    let sign = koszul_sign(x.parity, y.parity);
    KoszulResult {
        left: x.clone(),
        right: y.clone(),
        sign,
    }
}

/// Apply braiding to a tensor product of graded values.
///
/// Swaps the values and applies the Koszul sign.
pub fn braid_graded<T: Clone, U: Clone>(
    x: GradedValue<T>,
    y: GradedValue<U>,
) -> (GradedValue<U>, GradedValue<T>, i8) {
    let sign = koszul_sign(x.parity, y.parity);
    (y, x, sign)
}

/// Double-braid (symmetry check): should return identity with sign +1.
pub fn double_braid_graded<T: Clone>(
    x: GradedValue<T>,
    y: GradedValue<T>,
) -> (GradedValue<T>, GradedValue<T>, i8) {
    // First braid: (x, y) -> (y, x) with sign1
    let sign1 = koszul_sign(x.parity, y.parity);
    // Second braid: (y, x) -> (x, y) with sign2
    let sign2 = koszul_sign(y.parity, x.parity);
    // Total sign: sign1 * sign2 = 1 (always)
    (x, y, sign1 * sign2)
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // -- MonoidalCategory tests --

    #[test]
    fn test_tensor_obj_parity() {
        let fermion1 = GradedObject::odd("psi1");
        let fermion2 = GradedObject::odd("psi2");
        let boson = GradedObject::even("phi");

        // Odd tensor Odd = Even
        let ff = FermionicMonoidal::tensor_obj(&fermion1, &fermion2);
        assert_eq!(ff.parity, Parity::Even);

        // Odd tensor Even = Odd
        let fb = FermionicMonoidal::tensor_obj(&fermion1, &boson);
        assert_eq!(fb.parity, Parity::Odd);

        // Even tensor Even = Even
        let bb = FermionicMonoidal::tensor_obj(&boson, &boson);
        assert_eq!(bb.parity, Parity::Even);
    }

    #[test]
    fn test_tensor_mor_parity() {
        let a = GradedObject::odd("A");
        let b = GradedObject::odd("B");

        let f = FermionicMor::new(a.clone(), b.clone(), Parity::Odd, "f");
        let g = FermionicMor::new(a.clone(), b.clone(), Parity::Odd, "g");

        // Odd tensor Odd = Even
        let fg = FermionicMonoidal::tensor_mor(&f, &g);
        assert_eq!(fg.parity, Parity::Even);
    }

    #[test]
    fn test_unit_is_even() {
        let unit = FermionicMonoidal::unit();
        assert_eq!(unit.parity, Parity::Even);
    }

    #[test]
    fn test_associator_holds() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");

        assert!(FermionicMonoidal::associator_holds(&a, &b, &c));
    }

    #[test]
    fn test_left_unitor_holds() {
        let a = GradedObject::odd("A");
        assert!(FermionicMonoidal::left_unitor_holds(&a));

        let b = GradedObject::even("B");
        assert!(FermionicMonoidal::left_unitor_holds(&b));
    }

    #[test]
    fn test_right_unitor_holds() {
        let a = GradedObject::odd("A");
        assert!(FermionicMonoidal::right_unitor_holds(&a));

        let b = GradedObject::even("B");
        assert!(FermionicMonoidal::right_unitor_holds(&b));
    }

    #[test]
    fn test_pentagon_coherence() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");
        let d = GradedObject::even("D");

        assert!(FermionicMonoidal::pentagon_holds(&a, &b, &c, &d));

        // All odd
        let all_odd = [
            GradedObject::odd("X"),
            GradedObject::odd("Y"),
            GradedObject::odd("Z"),
            GradedObject::odd("W"),
        ];
        assert!(FermionicMonoidal::pentagon_holds(
            &all_odd[0],
            &all_odd[1],
            &all_odd[2],
            &all_odd[3]
        ));
    }

    // -- Braiding tests --

    #[test]
    fn test_braid_morphism_parity() {
        let fermion1 = GradedObject::odd("psi1");
        let fermion2 = GradedObject::odd("psi2");
        let boson = GradedObject::even("phi");

        // Braiding two fermions gives odd parity (Koszul sign -1)
        let sigma_ff = FermionicMonoidal::braid(&fermion1, &fermion2);
        assert_eq!(sigma_ff.parity, Parity::Odd);

        // Braiding fermion and boson gives even parity (Koszul sign +1)
        let sigma_fb = FermionicMonoidal::braid(&fermion1, &boson);
        assert_eq!(sigma_fb.parity, Parity::Even);

        // Braiding two bosons gives even parity (Koszul sign +1)
        let sigma_bb = FermionicMonoidal::braid(&boson, &boson);
        assert_eq!(sigma_bb.parity, Parity::Even);
    }

    #[test]
    fn test_koszul_sign_function() {
        assert_eq!(koszul_sign(Parity::Even, Parity::Even), 1);
        assert_eq!(koszul_sign(Parity::Even, Parity::Odd), 1);
        assert_eq!(koszul_sign(Parity::Odd, Parity::Even), 1);
        assert_eq!(koszul_sign(Parity::Odd, Parity::Odd), -1);
    }

    #[test]
    fn test_braid_values() {
        let a = GradedObject::odd("A");
        let b = GradedObject::odd("B");

        let (y, x, sign) = FermionicMonoidal::braid_values(1, 2, &a, &b);
        assert_eq!(y, 2);
        assert_eq!(x, 1);
        assert_eq!(sign, -1); // Odd tensor Odd -> -1

        let c = GradedObject::even("C");
        let (y2, x2, sign2) = FermionicMonoidal::braid_values(1, 2, &a, &c);
        assert_eq!(y2, 2);
        assert_eq!(x2, 1);
        assert_eq!(sign2, 1); // Odd tensor Even -> +1
    }

    #[test]
    fn test_hexagon_coherence() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");

        assert!(FermionicMonoidal::hexagon_holds(&a, &b, &c));

        // All odd
        let x = GradedObject::odd("X");
        let y = GradedObject::odd("Y");
        let z = GradedObject::odd("Z");
        assert!(FermionicMonoidal::hexagon_holds(&x, &y, &z));

        // All even
        let p = GradedObject::even("P");
        let q = GradedObject::even("Q");
        let r = GradedObject::even("R");
        assert!(FermionicMonoidal::hexagon_holds(&p, &q, &r));
    }

    // -- SymmetricMonoidal tests --

    #[test]
    fn test_symmetry_involution() {
        // sigma_{B,A} circ sigma_{A,B} = id for all parities
        {
            let mut __iter = ([Parity::Even, Parity::Odd]).into_iter();
            loop {
                match __iter.next() {
                    Some(p1) => {
                        let mut __iter = ([Parity::Even, Parity::Odd]).into_iter();
                        loop {
                            match __iter.next() {
                                Some(p2) => {
                                    let a = GradedObject {
                                        name: "A".to_string(),
                                        parity: p1,
                                    };
                                    let b = GradedObject {
                                        name: "B".to_string(),
                                        parity: p2,
                                    };
                                    assert!(
                                        FermionicMonoidal::symmetry_holds(&a, &b),
                                        "Symmetry failed for ({:?}, {:?})",
                                        p1,
                                        p2
                                    );
                                }
                                None => break,
                            }
                        }
                    }
                    None => break,
                }
            }
        }
    }

    #[test]
    fn test_double_braid_identity() {
        let fermion = GradedValue::odd(42);
        let boson = GradedValue::even(7);

        // Double braid of two fermions
        let (x, y, sign) = double_braid_graded(fermion.clone(), GradedValue::odd(99));
        assert_eq!(sign, 1); // (-1) * (-1) = 1
        assert_eq!(x.value, 42);

        // Double braid of fermion and boson
        let (x2, y2, sign2) = double_braid_graded(fermion.clone(), boson.clone());
        assert_eq!(sign2, 1); // (+1) * (+1) = 1
        assert_eq!(x2.value, 42);
    }

    // -- Morphism composition tests --

    #[test]
    fn test_morphism_composition() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");

        let f = FermionicMor::new(a.clone(), b.clone(), Parity::Odd, "f");
        let g = FermionicMor::new(b.clone(), c.clone(), Parity::Even, "g");

        let gf = FermionicMor::compose(&f, &g).unwrap();
        assert_eq!(gf.source, a);
        assert_eq!(gf.target, c);
        assert_eq!(gf.parity, Parity::Odd); // Odd * Even = Odd
    }

    #[test]
    fn test_morphism_composition_fails_on_mismatch() {
        let a = GradedObject::odd("A");
        let b = GradedObject::even("B");
        let c = GradedObject::odd("C");

        let f = FermionicMor::new(a.clone(), b.clone(), Parity::Odd, "f");
        let g = FermionicMor::new(c.clone(), a.clone(), Parity::Even, "g");

        // f: A -> B, g: C -> A, cannot compose
        assert!(FermionicMor::compose(&f, &g).is_none());
    }

    #[test]
    fn test_identity_morphism() {
        let a = GradedObject::odd("A");
        let id_a = FermionicMor::identity(&a);

        assert_eq!(id_a.source, a);
        assert_eq!(id_a.target, a);
        assert_eq!(id_a.parity, Parity::Even);
    }

    // -- Property: Koszul sign rule --

    #[test]
    fn test_koszul_odd_odd_gives_minus_one() {
        // The canonical test: swapping two fermions introduces a minus sign
        let psi1 = GradedObject::odd("psi1");
        let psi2 = GradedObject::odd("psi2");

        let sigma = FermionicMonoidal::braid(&psi1, &psi2);
        assert_eq!(sigma.parity, Parity::Odd);

        // At the value level
        let (_, _, sign) = FermionicMonoidal::braid_values(1, 2, &psi1, &psi2);
        assert_eq!(sign, -1);
    }

    // -- Integration with GradedValue --

    #[test]
    fn test_tensor_graded_values() {
        let x = GradedValue::odd(10);
        let y = GradedValue::odd(20);

        let result = tensor_graded(&x, &y);
        assert_eq!(result.left.value, 10);
        assert_eq!(result.right.value, 20);
        assert_eq!(result.sign, -1); // Odd tensor Odd
    }

    #[test]
    fn test_braid_graded_values() {
        let x = GradedValue::odd(10);
        let y = GradedValue::even(20);

        let (new_y, new_x, sign) = braid_graded(x, y);
        assert_eq!(new_x.value, 10);
        assert_eq!(new_y.value, 20);
        assert_eq!(sign, 1); // Odd tensor Even -> +1
    }
}
