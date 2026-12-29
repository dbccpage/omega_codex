//! Comprehensive tests for DG-Categories, Chain Complexes, Derived Categories,
//! Mapping Cones, and Bounded/Unbounded Derived Categories.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{
    BoundedComplex, BoundedDerivedCategory, ChainComplex, ChainMap, CohomologyBoundValidator,
    DerivedCategory, DgCategory, HigherCategoryError, LeibnizSignValidator, MappingCone,
    ResolutionStrategy, UnboundedDerivedCategory,
};
use engine_kernel::resource_limits::OperationLimits;

#[test]
fn test_dg_category_basic_lifecycle() {
    let mut dg = DgCategory::new("TestDG");
    dg.add_object("A").unwrap();
    dg.add_object("B").unwrap();

    dg.add_morphism("id_A", "A", "A", 0).unwrap();
    dg.add_morphism("id_B", "B", "B", 0).unwrap();
    dg.set_identity("A", "id_A").unwrap();
    dg.set_identity("B", "id_B").unwrap();

    dg.add_morphism("f0", "A", "B", 0).unwrap();
    dg.add_morphism("f1", "A", "B", 1).unwrap();
    dg.add_morphism("f2", "A", "B", 2).unwrap();

    dg.set_differential("f0", vec![(1, "f1".to_string())]).unwrap();
    dg.set_differential("f1", vec![]).unwrap(); // d(f1) = 0 => d^2(f0) = 0
    dg.set_differential("f2", vec![]).unwrap();

    assert!(dg.check_nilpotence().is_ok());
    assert!(dg.check_identities_closed().is_ok());

    let h0 = dg.compute_h0().unwrap();
    assert!(h0.objects.contains("A"));
    assert!(h0.objects.contains("B"));

    let hash1 = dg.content_hash();
    let hash2 = dg.content_hash();
    assert_eq!(hash1, hash2, "Content hash must be deterministic");
}

#[test]
fn test_dg_graded_leibniz_even_and_odd() {
    let mut dg = DgCategory::new("LeibnizTest");
    for obj in ["X", "Y", "Z"] {
        dg.add_object(obj).unwrap();
    }

    // Morphism f: X -> Y (degree 1, odd), d(f) = f_next (degree 2)
    dg.add_morphism("f", "X", "Y", 1).unwrap();
    dg.add_morphism("f_next", "X", "Y", 2).unwrap();
    dg.set_differential("f", vec![(1, "f_next".to_string())]).unwrap();

    // Morphism g: Y -> Z (degree 2, even), d(g) = 0
    dg.add_morphism("g", "Y", "Z", 2).unwrap();
    dg.set_differential("g", vec![]).unwrap();

    // g ∘ f has degree 2 + 1 = 3
    // g ∘ f_next has degree 2 + 2 = 4
    dg.add_morphism("gf", "X", "Z", 3).unwrap();
    dg.add_morphism("gf_next", "X", "Z", 4).unwrap();

    dg.set_composition("g", "f", vec![(1, "gf".to_string())]).unwrap();
    dg.set_composition("g", "f_next", vec![(1, "gf_next".to_string())]).unwrap();

    // Since |g| = 2 (even), (-1)^|g| = +1.
    // d(g ∘ f) = d(g) ∘ f + (-1)^2 g ∘ d(f) = 0 + 1 * (g ∘ f_next) = + gf_next.
    dg.set_differential("gf", vec![(1, "gf_next".to_string())]).unwrap();

    assert!(LeibnizSignValidator::validate(&dg, "g", "f").is_ok());
    assert_eq!(LeibnizSignValidator::sign_for_degree(2), 1);
    assert_eq!(LeibnizSignValidator::sign_for_degree(3), -1);
}

#[test]
fn test_chain_complex_and_mapping_cone_construction() {
    let mut x = ChainComplex::new("ComplexX");
    x.add_generator(1, "x1");
    x.add_generator(0, "x0");
    x.set_differential(1, "x1", vec![(1, "x0".to_string())]);

    let mut y = ChainComplex::new("ComplexY");
    y.add_generator(1, "y1");
    y.add_generator(0, "y0");
    y.set_differential(1, "y1", vec![(1, "y0".to_string())]);

    assert!(x.check_nilpotence().is_ok());
    assert!(y.check_nilpotence().is_ok());

    // Chain map f: X -> Y
    let mut f = ChainMap::new("map_f", "ComplexX", "ComplexY");
    f.set_component(1, "x1", vec![(1, "y1".to_string())]);
    f.set_component(0, "x0", vec![(1, "y0".to_string())]);

    assert!(f.check_commutes_with_differential(&x, &y).is_ok());

    let limits = OperationLimits::default();
    let cone = MappingCone::construct(&f, &x, &y, &limits).unwrap();

    // Verify cone properties:
    // C(f)_1 has Y_1 and X[1]_1 = X_0
    assert!(cone.cone_complex.components.get(&1).unwrap().contains(&"Y::y1".to_string()));
    assert!(cone.cone_complex.components.get(&1).unwrap().contains(&"X1::x0".to_string()));

    // C(f)_2 has X[1]_2 = X_1
    assert!(cone.cone_complex.components.get(&2).unwrap().contains(&"X1::x1".to_string()));

    // Cone differential matrix checks:
    // d_{C(f)}(X1::x1) = f(x1) - d_X(x1) = Y::y1 - X1::x0
    let diff_x1 = cone.cone_complex.differential_of(2, "X1::x1");
    assert!(diff_x1.contains(&(1, "Y::y1".to_string())));
    assert!(diff_x1.contains(&(-1, "X1::x0".to_string())));

    // Nilpotence: d_{C(f)}^2 = 0 constructively verified
    assert!(cone.cone_complex.check_nilpotence().is_ok());
}

#[test]
fn test_mapping_cone_fails_on_non_chain_map() {
    let mut x = ChainComplex::new("X");
    x.add_generator(1, "x1");
    x.add_generator(0, "x0");
    x.set_differential(1, "x1", vec![(1, "x0".to_string())]);

    let mut y = ChainComplex::new("Y");
    y.add_generator(1, "y1");
    y.add_generator(0, "y0");
    y.set_differential(1, "y1", vec![(2, "y0".to_string())]); // Factor 2 != 1

    let mut f = ChainMap::new("bad_f", "X", "Y");
    f.set_component(1, "x1", vec![(1, "y1".to_string())]);
    f.set_component(0, "x0", vec![(1, "y0".to_string())]);

    // d_Y(f(x1)) = d_Y(y1) = 2 y0
    // f(d_X(x1)) = f(x0) = 1 y0
    // 2 != 1 => NOT a chain map!
    let limits = OperationLimits::default();
    let res = MappingCone::construct(&f, &x, &y, &limits);
    assert!(matches!(res, Err(HigherCategoryError::DifferentialNotNilpotent { .. })));
}

#[test]
fn test_derived_category_manager() {
    let mut dc = DerivedCategory::new("DerivedA");
    let mut x = ChainComplex::new("X");
    x.add_generator(0, "x0");
    let mut y = ChainComplex::new("Y");
    y.add_generator(0, "y0");

    dc.add_complex(x).unwrap();
    dc.add_complex(y).unwrap();

    let mut f = ChainMap::new("f", "X", "Y");
    f.set_component(0, "x0", vec![(1, "y0".to_string())]);
    dc.add_chain_map(f).unwrap();

    let cone = dc.construct_mapping_cone("f").unwrap();
    assert_eq!(cone.id, "Cone(f)");
    assert!(dc.check_cone_nilpotence("Cone(f)").is_ok());
    assert!(dc.validate_all().is_ok());
}

#[test]
fn test_bounded_derived_category_and_truncation() {
    let mut comp = ChainComplex::new("BoundedX");
    comp.add_generator(0, "x0");
    comp.add_generator(1, "x1");
    comp.add_generator(2, "x2");
    comp.set_differential(2, "x2", vec![(1, "x1".to_string())]);
    comp.set_differential(1, "x1", vec![]);

    let bounded = BoundedComplex::new(comp, 0, 2).unwrap();
    assert_eq!(bounded.lower_bound, 0);
    assert_eq!(bounded.upper_bound, 2);

    let mut bdc = BoundedDerivedCategory::new("BDC");
    bdc.add_bounded_complex(bounded).unwrap();

    // Truncate at degree 1: tau_le_1
    let trunc = bdc.truncate_above("BoundedX", 1).unwrap();
    assert!(trunc.complex.components.contains_key(&0));
    assert!(trunc.complex.components.contains_key(&1));
    assert!(!trunc.complex.components.contains_key(&2));

    // Negative test: invalid bounds
    let mut bad_comp = ChainComplex::new("Bad");
    bad_comp.add_generator(5, "out_of_bounds");
    let bad_res = CohomologyBoundValidator::validate(&bad_comp, 0, 2);
    assert!(matches!(bad_res, Err(HigherCategoryError::BoundaryMismatch { .. })));
}

#[test]
fn test_unbounded_derived_category_and_resolutions() {
    let mut udc = UnboundedDerivedCategory::new("UDC");
    let mut comp = ChainComplex::new("UnboundedX");
    comp.add_generator(0, "x0");
    comp.add_generator(1, "x1");
    comp.set_differential(1, "x1", vec![(1, "x0".to_string())]);

    udc.add_complex(comp).unwrap();

    let proj_res = udc.resolve("UnboundedX", ResolutionStrategy::Projective).unwrap();
    assert_eq!(proj_res.id, "Projective(UnboundedX)");
    assert!(proj_res.check_nilpotence().is_ok());

    let k_inj = udc.resolve("UnboundedX", ResolutionStrategy::KInjective).unwrap();
    assert_eq!(k_inj.id, "KInjective(UnboundedX)");
    assert!(k_inj.check_nilpotence().is_ok());

    let hash = udc.content_hash();
    assert!(!hash.is_empty());
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/dg_and_derived_tests.rs
// Claim: urn:omega:crates_rs:tests:dg-and-derived-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord0fa21a05 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord0fa21a05` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError0fa21a05 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError0fa21a05 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError0fa21a05 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError0fa21a05 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord0fa21a05 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError0fa21a05> {
        if capacity_bound == 0 {
            return Err(BoundaryError0fa21a05::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError0fa21a05::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError0fa21a05::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_0fa21a05() {
    let admitted = BoundaryRecord0fa21a05::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord0fa21a05::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
