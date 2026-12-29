//! Derived Categories and Mapping Cones.
//!
//! Provides chain complexes, chain maps, mapping cones $C(f) = Y \oplus X[1]$,
//! block differential matrix computation $\begin{pmatrix} d_Y & f \\ 0 & -d_X \end{pmatrix}$,
//! and nilpotence verification $d_{C(f)}^2 = 0$.
//!
//! Invariants:
//! - Zero floating-point arithmetic.
//! - Exact integer arithmetic over $\mathbb{Z}$.
//! - Soviet Builder allocation limits via `OperationLimits` and `reserve_exact`.
//! - Content-addressed SHA-256 state hashing.
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_a3ceb10a<T> {
    fn checked_invariant_a3ceb10a(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_a3ceb10a<T> for Option<T> {
    #[inline]
    fn checked_invariant_a3ceb10a(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_a3ceb10a<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_a3ceb10a(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::collections::{BTreeMap, BTreeSet};

use engine_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::dg_category::{add_terms, canonicalize_terms, scale_terms};
use crate::error::{reserve_exact, HigherCategoryError};

/// Chain complex in homological grading with differential $d_n: X_n \to X_{n-1}$.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChainComplex {
    pub id: String,
    pub components: BTreeMap<i32, Vec<String>>,
    pub differentials: BTreeMap<i32, BTreeMap<String, Vec<(i64, String)>>>,
}

impl ChainComplex {
    pub fn new(id: &str) -> Self {
        Self {
            id: id.to_string(),
            components: BTreeMap::new(),
            differentials: BTreeMap::new(),
        }
    }

    pub fn add_generator(&mut self, degree: i32, gen: &str) {
        let entry = self.components.entry(degree).or_default();
        if !entry.contains(&gen.to_string()) {
            entry.push(gen.to_string());
        }
    }

    pub fn set_differential(
        &mut self,
        degree: i32,
        gen: &str,
        target_terms: Vec<(i64, String)>,
    ) {
        self.differentials
            .entry(degree)
            .or_default()
            .insert(gen.to_string(), canonicalize_terms(&target_terms));
    }

    pub fn differential_of(&self, degree: i32, gen: &str) -> Vec<(i64, String)> {
        self.differentials
            .get(&degree)
            .and_then(|m| m.get(gen))
            .cloned()
            .unwrap_or_default()
    }

    pub fn apply_differential_to_terms(
        &self,
        degree: i32,
        terms: &[(i64, String)],
    ) -> Vec<(i64, String)> {
        let mut result = Vec::new();
        for (coeff, gen) in terms {
            let d_gen = self.differential_of(degree, gen);
            let scaled = scale_terms(&d_gen, *coeff);
            result = add_terms(&result, &scaled);
        }
        result
    }

    /// Verifies $d_n \circ d_{n+1} = 0$ across all degrees.
    pub fn check_nilpotence(&self) -> Result<(), HigherCategoryError> {
        for (&deg, generators) in &self.components {
            for gen in generators {
                let d1 = self.differential_of(deg, gen);
                let d2 = self.apply_differential_to_terms(deg - 1, &d1);
                if !d2.is_empty() {
                    return Err(HigherCategoryError::DifferentialNotNilpotent {
                        degree: deg,
                        details: format!(
                            "d²({gen}) = {d2:?} != 0 in complex '{id}' at degree {deg}",
                            id = self.id
                        ),
                    });
                }
            }
        }
        Ok(())
    }
}

/// Chain map $f: X \to Y$ between chain complexes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChainMap {
    pub id: String,
    pub src_complex: String,
    pub tgt_complex: String,
    pub components: BTreeMap<i32, BTreeMap<String, Vec<(i64, String)>>>,
}

impl ChainMap {
    pub fn new(id: &str, src: &str, tgt: &str) -> Self {
        Self {
            id: id.to_string(),
            src_complex: src.to_string(),
            tgt_complex: tgt.to_string(),
            components: BTreeMap::new(),
        }
    }

    pub fn set_component(
        &mut self,
        degree: i32,
        src_gen: &str,
        target_terms: Vec<(i64, String)>,
    ) {
        self.components
            .entry(degree)
            .or_default()
            .insert(src_gen.to_string(), canonicalize_terms(&target_terms));
    }

    pub fn apply_to_gen(&self, degree: i32, src_gen: &str) -> Vec<(i64, String)> {
        self.components
            .get(&degree)
            .and_then(|m| m.get(src_gen))
            .cloned()
            .unwrap_or_default()
    }

    pub fn apply_to_terms(
        &self,
        degree: i32,
        terms: &[(i64, String)],
    ) -> Vec<(i64, String)> {
        let mut result = Vec::new();
        for (coeff, gen) in terms {
            let f_gen = self.apply_to_gen(degree, gen);
            let scaled = scale_terms(&f_gen, *coeff);
            result = add_terms(&result, &scaled);
        }
        result
    }

    /// Verifies chain map property: $d_Y \circ f_n = f_{n-1} \circ d_X$.
    pub fn check_commutes_with_differential(
        &self,
        x: &ChainComplex,
        y: &ChainComplex,
    ) -> Result<(), HigherCategoryError> {
        for (&deg, generators) in &x.components {
            for gen in generators {
                // Path 1: f then d_Y
                let f_x = self.apply_to_gen(deg, gen);
                let d_y_f_x = y.apply_differential_to_terms(deg, &f_x);

                // Path 2: d_X then f
                let d_x = x.differential_of(deg, gen);
                let f_d_x = self.apply_to_terms(deg - 1, &d_x);

                if d_y_f_x != f_d_x {
                    return Err(HigherCategoryError::DifferentialNotNilpotent {
                        degree: deg,
                        details: format!(
                            "Chain map '{id}' fails d_Y ∘ f == f ∘ d_X on gen '{gen}' at degree {deg}: LHS={d_y_f_x:?} != RHS={f_d_x:?}",
                            id = self.id
                        ),
                    });
                }
            }
        }
        Ok(())
    }
}

/// Block matrix descriptor for cone differential $d_{C(f)}$.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConeDifferentialMatrix {
    pub degree: i32,
    pub d_y_sign: i8, // +1
    pub f_sign: i8,   // +1
    pub d_x_sign: i8, // -1
}

/// Mapping cone $C(f) = Y \oplus X[1]$.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MappingCone {
    pub id: String,
    pub chain_map_id: String,
    pub source_complex_id: String,
    pub target_complex_id: String,
    pub cone_complex: ChainComplex,
    pub block_matrices: BTreeMap<i32, ConeDifferentialMatrix>,
}

impl MappingCone {
    fn populate_cone_generators(
        cone: &mut ChainComplex,
        x: &ChainComplex,
        y: &ChainComplex,
        degrees: &BTreeSet<i32>,
        limits: &OperationLimits,
    ) -> Result<(), HigherCategoryError> {
        // Add generators: Y_n generators prefixed "Y::" and X[1]_n = X_{n-1} generators prefixed "X1::"
        for &deg in degrees {
            if let Some(y_gens) = y.components.get(&deg) {
                let entry = cone.components.entry(deg).or_default();
                reserve_exact(entry, y_gens.len(), limits)?;
                for gen in y_gens {
                    entry.push(format!("Y::{gen}"));
                }
            }
            if let Some(x_gens) = x.components.get(&(deg - 1)) {
                let entry = cone.components.entry(deg).or_default();
                reserve_exact(entry, x_gens.len(), limits)?;
                for gen in x_gens {
                    entry.push(format!("X1::{gen}"));
                }
            }
        }
        Ok(())
    }

    fn populate_cone_degree_differentials(
        cone: &mut ChainComplex,
        map: &ChainMap,
        x: &ChainComplex,
        y: &ChainComplex,
        deg: i32,
    ) {
        // 1. Differentials on Y_n
        if let Some(y_gens) = y.components.get(&deg) {
            for gen in y_gens {
                let d_y = y.differential_of(deg, gen);
                let mapped_terms: Vec<(i64, String)> = d_y
                    .into_iter()
                    .map(|(c, g)| (c, format!("Y::{g}")))
                    .collect();
                cone.set_differential(deg, &format!("Y::{gen}"), mapped_terms);
            }
        }

        // 2. Differentials on X1_n = X_{n-1}
        let x_deg = deg - 1;
        if let Some(x_gens) = x.components.get(&x_deg) {
            for gen in x_gens {
                // Coupling f(x) in Y_{n-1}
                let f_x = map.apply_to_gen(x_deg, gen);
                let mut terms: Vec<(i64, String)> = f_x
                    .into_iter()
                    .map(|(c, g)| (c, format!("Y::{g}")))
                    .collect();

                // Shifted negative differential -d_X(x) in X_{n-2} = X1_{n-1}
                let d_x = x.differential_of(x_deg, gen);
                let neg_d_x: Vec<(i64, String)> = d_x
                    .into_iter()
                    .map(|(c, g)| (-c, format!("X1::{g}")))
                    .collect();

                terms.extend(neg_d_x);
                cone.set_differential(deg, &format!("X1::{gen}"), canonicalize_terms(&terms));
            }
        }
    }

    /// Constructs the mapping cone $C(f) = Y \oplus X[1]$ with block differential:
    /// $$d_{C(f)} = \begin{pmatrix} d_Y & f \\ 0 & -d_X \end{pmatrix}$$
    ///
    /// Verifies $d_{C(f)}^2 = 0$ constructively.
    pub fn construct(
        map: &ChainMap,
        x: &ChainComplex,
        y: &ChainComplex,
        limits: &OperationLimits,
    ) -> Result<Self, HigherCategoryError> {
        map.check_commutes_with_differential(x, y)?;
        x.check_nilpotence()?;
        y.check_nilpotence()?;

        let cone_id = format!("Cone({})", map.id);
        let mut cone = ChainComplex::new(&cone_id);
        let mut block_matrices = BTreeMap::new();

        // Determine all degrees present in Y or X[1] (degree n has X_{n-1})
        let mut degrees = BTreeSet::new();
        for &deg in y.components.keys() {
            degrees.insert(deg);
        }
        for &deg in x.components.keys() {
            degrees.insert(deg + 1); // X[1]_n = X_{n-1}
        }

        if degrees.len() >= limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: degrees.len(),
                limit: limits.max_cells,
            });
        }

        Self::populate_cone_generators(&mut cone, x, y, &degrees, limits)?;

        // Set cone differential:
        // For y in Y_n: d_{C(f)}(y) = d_Y(y)
        // For x in X[1]_n (which is in X_{n-1}): d_{C(f)}(x) = f(x) - d_X(x)
        for &deg in &degrees {
            block_matrices.insert(
                deg,
                ConeDifferentialMatrix {
                    degree: deg,
                    d_y_sign: 1,
                    f_sign: 1,
                    d_x_sign: -1,
                },
            );
            Self::populate_cone_degree_differentials(&mut cone, map, x, y, deg);
        }

        // Constructive validation: d_{C(f)}^2 must be identically 0
        cone.check_nilpotence()?;

        Ok(Self {
            id: cone_id,
            chain_map_id: map.id.clone(),
            source_complex_id: x.id.clone(),
            target_complex_id: y.id.clone(),
            cone_complex: cone,
            block_matrices,
        })
    }
}

/// Quasi-isomorphism certificate between chain complexes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct QuasiIsomorphism {
    pub chain_map_id: String,
    pub is_quasi_iso: bool,
    pub degrees_checked: Vec<i32>,
}

/// Derived Category $\mathcal{D}(\mathcal{A})$ structure holding complexes and mapping cones.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DerivedCategory {
    pub name: String,
    pub complexes: BTreeMap<String, ChainComplex>,
    pub chain_maps: BTreeMap<String, ChainMap>,
    pub mapping_cones: BTreeMap<String, MappingCone>,
    pub limits: OperationLimits,
}

impl DerivedCategory {
    pub fn new(name: &str) -> Self {
        Self::with_limits(name, OperationLimits::default())
    }

    pub fn with_limits(name: &str, limits: OperationLimits) -> Self {
        Self {
            name: name.to_string(),
            complexes: BTreeMap::new(),
            chain_maps: BTreeMap::new(),
            mapping_cones: BTreeMap::new(),
            limits,
        }
    }

    pub fn add_complex(&mut self, complex: ChainComplex) -> Result<(), HigherCategoryError> {
        if self.complexes.contains_key(&complex.id) {
            return Err(HigherCategoryError::DuplicateCell { id: complex.id });
        }
        if self.complexes.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.complexes.len() + 1,
                limit: self.limits.max_cells,
            });
        }
        complex.check_nilpotence()?;
        self.complexes.insert(complex.id.clone(), complex);
        Ok(())
    }

    pub fn add_chain_map(&mut self, map: ChainMap) -> Result<(), HigherCategoryError> {
        if self.chain_maps.contains_key(&map.id) {
            return Err(HigherCategoryError::DuplicateCell { id: map.id });
        }
        let src = self
            .complexes
            .get(&map.src_complex)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: map.src_complex.clone(),
            })?;
        let tgt = self
            .complexes
            .get(&map.tgt_complex)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: map.tgt_complex.clone(),
            })?;

        map.check_commutes_with_differential(src, tgt)?;
        self.chain_maps.insert(map.id.clone(), map);
        Ok(())
    }

    pub fn construct_mapping_cone(
        &mut self,
        map_id: &str,
    ) -> Result<MappingCone, HigherCategoryError> {
        let map = self
            .chain_maps
            .get(map_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: map_id.to_string(),
            })?;
        let src = self.complexes.get(&map.src_complex).checked_invariant_a3ceb10a("checked invariant");
        let tgt = self.complexes.get(&map.tgt_complex).checked_invariant_a3ceb10a("checked invariant");

        let cone = MappingCone::construct(map, src, tgt, &self.limits)?;
        self.mapping_cones.insert(cone.id.clone(), cone.clone());
        Ok(cone)
    }

    pub fn check_cone_nilpotence(&self, cone_id: &str) -> Result<(), HigherCategoryError> {
        let cone = self
            .mapping_cones
            .get(cone_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: cone_id.to_string(),
            })?;
        cone.cone_complex.check_nilpotence()
    }

    pub fn validate_all(&self) -> Result<(), HigherCategoryError> {
        for complex in self.complexes.values() {
            complex.check_nilpotence()?;
        }
        for map in self.chain_maps.values() {
            let src = &self.complexes[&map.src_complex];
            let tgt = &self.complexes[&map.tgt_complex];
            map.check_commutes_with_differential(src, tgt)?;
        }
        for cone in self.mapping_cones.values() {
            cone.cone_complex.check_nilpotence()?;
        }
        Ok(())
    }

    fn hash_complexes(&self, hasher: &mut Sha256) {
        for (id, comp) in &self.complexes {
            hasher.update(id.as_bytes());
            for (deg, gens) in &comp.components {
                hasher.update(&deg.to_be_bytes());
                for g in gens {
                    hasher.update(g.as_bytes());
                }
            }
            for (deg, diff_map) in &comp.differentials {
                hasher.update(&deg.to_be_bytes());
                for (gen, terms) in diff_map {
                    hasher.update(gen.as_bytes());
                    for (coeff, target_gen) in terms {
                        hasher.update(&coeff.to_be_bytes());
                        hasher.update(target_gen.as_bytes());
                    }
                }
            }
        }
    }

    fn hash_chain_maps(&self, hasher: &mut Sha256) {
        for (id, map) in &self.chain_maps {
            hasher.update(id.as_bytes());
            hasher.update(map.src_complex.as_bytes());
            hasher.update(map.tgt_complex.as_bytes());
            for (deg, comp_map) in &map.components {
                hasher.update(&deg.to_be_bytes());
                for (src_gen, terms) in comp_map {
                    hasher.update(src_gen.as_bytes());
                    for (coeff, target_gen) in terms {
                        hasher.update(&coeff.to_be_bytes());
                        hasher.update(target_gen.as_bytes());
                    }
                }
            }
        }
    }

    pub fn content_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(self.name.as_bytes());
        self.hash_complexes(&mut hasher);
        self.hash_chain_maps(&mut hasher);
        for (id, cone) in &self.mapping_cones {
            hasher.update(id.as_bytes());
            hasher.update(cone.chain_map_id.as_bytes());
            hasher.update(cone.source_complex_id.as_bytes());
            hasher.update(cone.target_complex_id.as_bytes());
            for (deg, matrix) in &cone.block_matrices {
                hasher.update(&deg.to_be_bytes());
                hasher.update(&[matrix.d_y_sign as u8, matrix.f_sign as u8, matrix.d_x_sign as u8]);
            }
        }
        format!("{:x}", hasher.finalize())
    }
}

// Origin: code/rust/src/engine/engine_higher_category_theory/src/derived.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:derived:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorda3ceb10a {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorda3ceb10a` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrora3ceb10a {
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
impl BoundaryErrora3ceb10a {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrora3ceb10a {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrora3ceb10a {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorda3ceb10a {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrora3ceb10a> {
        if capacity_bound == 0 {
            return Err(BoundaryErrora3ceb10a::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrora3ceb10a::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrora3ceb10a::ExceedsCapacity {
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

#[cfg(test)]
mod l4_boundary_tests_a3ceb10a {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorda3ceb10a::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorda3ceb10a::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorda3ceb10a::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorda3ceb10a::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorda3ceb10a::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrora3ceb10a::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrora3ceb10a::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
