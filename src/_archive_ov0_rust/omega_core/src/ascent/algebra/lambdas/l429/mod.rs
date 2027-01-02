//! --- yaml
//! title: structural_compatibility_predicates
//! file_name: mod.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l429/mod.rs
//! status: Liquid
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier
//! substrate: Rust
//! lambda: L429
//! tower_address: ascent/lambdas/l429/mod.rs
//! description: >
//!   Structural compatibility predicates for categorical composition.
//!   Extracted from CategoryGraph (auto_p_db/category_graph.rs) to enable
//!   reuse across the tower without depending on the full CategoryGraph struct.
//!
//!   Two predicates:
//!     1. dim_compatible — dimensional bound matching at junction types
//!     2. gluing_compatible — sheaf gluing axiom for Product types
//!
//!   These are pure functions operating on explicit data (HashMap, RegistryEntry)
//!   rather than methods on a stateful struct.
//! ---

use std::collections::{HashMap, HashSet};

use pyo3::prelude::*;

use crate::define_atp_engine;
use crate::omega_engine::omega_engine_python_bridge::{CatObject, ObjectKind};
use crate::omega_engine::registry::RegistryEntry;

define_atp_engine!(
    Name: StructuralCompatibilityPredicates,
    Tier: Tier1,
    Contractibility: true,
    DescentDimension: 0.0,
    Irreversible: false
);

// ---------------------------------------------------------------------------
// 1. Dimensional Compatibility Predicate
// ---------------------------------------------------------------------------

/// Returns true if the composition f;g is dimensionally valid.
///
/// For morphisms f: A -> B and g: B -> C, checks whether the dimensional
/// bound on B (as f's target) matches the dimensional bound on B (as g's source).
///
/// If either endpoint has no declared dim_bound, the composition is
/// unconstrained and allowed.
///
/// # Arguments
/// * `dim_bounds` - Map from type names to their dimensional bounds
/// * `f` - The first morphism (to be composed on the left)
/// * `g` - The second morphism (to be composed on the right)
///
/// # Returns
/// `true` if f and g are dimensionally compatible for composition
pub fn dim_compatible(
    dim_bounds: &HashMap<String, usize>,
    f: &RegistryEntry,
    g: &RegistryEntry,
) -> bool {
    let f_target_dim = dim_bounds.get(&f.meta.target);
    let g_source_dim = dim_bounds.get(&g.meta.source);
    match (f_target_dim, g_source_dim) {
        (Some(a), Some(b)) => a == b,
        _ => true, // unconstrained = always compatible
    }
}

// ---------------------------------------------------------------------------
// 2. Gluing Compatibility Predicate
// ---------------------------------------------------------------------------

/// Returns true if the composition f;g satisfies the sheaf gluing axiom
/// for Product types.
///
/// For Product types, f's target must produce components that cover g's
/// source components. If the junction type is not a Product (or has no
/// components), the check is unconstrained and returns true.
///
/// This enforces the categorical requirement that when composing through
/// a product type, all required components must be available.
///
/// # Arguments
/// * `objects` - Map from type names to their CatObject definitions
/// * `f` - The first morphism (to be composed on the left)
/// * `g` - The second morphism (to be composed on the right)
///
/// # Returns
/// `true` if f and g satisfy the gluing compatibility condition
pub fn gluing_compatible(
    objects: &HashMap<String, CatObject>,
    f: &RegistryEntry,
    g: &RegistryEntry,
) -> bool {
    let junction = &f.meta.target;
    let obj = match objects.get(junction) {
        Some(o) => o,
        None => return true, // unknown type = unconstrained
    };

    // Only enforce gluing for Product types with declared components
    if obj.kind != ObjectKind::Product || obj.components.is_empty() {
        return true;
    }

    // g's source must be the same junction type
    let g_obj = match objects.get(&g.meta.source) {
        Some(o) => o,
        None => return true,
    };

    if g_obj.kind != ObjectKind::Product || g_obj.components.is_empty() {
        return true;
    }

    // Gluing axiom: every component required by g's source must be
    // present in f's target. f's target components must be a superset
    // of g's source components.
    let f_components: HashSet<&str> = obj.components.iter().map(|s| s.as_str()).collect();
    g_obj
        .components
        .iter()
        .all(|c| f_components.contains(c.as_str()))
}

// ---------------------------------------------------------------------------
// 3. PyO3 Bridge Functions
// ---------------------------------------------------------------------------

/// Python bridge: Check dimensional compatibility for a composition.
///
/// Takes JSON-serialized dim_bounds map and morphism entries.
#[pyfunction]
pub fn py_dim_compatible(dim_bounds_json: &str, f_json: &str, g_json: &str) -> PyResult<bool> {
    let dim_bounds: HashMap<String, usize> =
        serde_json::from_str(dim_bounds_json).map_err(|e| {
            pyo3::exceptions::PyValueError::new_err(format!("Invalid dim_bounds JSON: {e}"))
        })?;
    let f: RegistryEntry = serde_json::from_str(f_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid f JSON: {e}")))?;
    let g: RegistryEntry = serde_json::from_str(g_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid g JSON: {e}")))?;

    Ok(dim_compatible(&dim_bounds, &f, &g))
}

/// Python bridge: Check gluing compatibility for a composition.
///
/// Takes JSON-serialized objects map and morphism entries.
#[pyfunction]
pub fn py_gluing_compatible(objects_json: &str, f_json: &str, g_json: &str) -> PyResult<bool> {
    let objects: HashMap<String, CatObject> = serde_json::from_str(objects_json).map_err(|e| {
        pyo3::exceptions::PyValueError::new_err(format!("Invalid objects JSON: {e}"))
    })?;
    let f: RegistryEntry = serde_json::from_str(f_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid f JSON: {e}")))?;
    let g: RegistryEntry = serde_json::from_str(g_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("Invalid g JSON: {e}")))?;

    Ok(gluing_compatible(&objects, &f, &g))
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::lambdas::l161::structcat::{MorphismKind, MorphismMeta};

    fn make_entry(id: &str, name: &str, source: &str, target: &str, domain: &str) -> RegistryEntry {
        RegistryEntry::new(
            MorphismMeta::new(id, name, source, target, MorphismKind::Compute, vec![]),
            0.9,
            domain,
            &format!("{}.py", name),
            100,
        )
    }

    // --- Dimensional Compatibility Tests ---

    #[test]
    fn test_dim_compatible_no_bounds() {
        // No dim bounds declared => always compatible
        let dim_bounds: HashMap<String, usize> = HashMap::new();
        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "B", "C", "test");
        assert!(dim_compatible(&dim_bounds, &f, &g));
    }

    #[test]
    fn test_dim_compatible_matching() {
        // Same dim on junction type => compatible
        let mut dim_bounds: HashMap<String, usize> = HashMap::new();
        dim_bounds.insert("B".into(), 2);
        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "B", "C", "test");
        assert!(dim_compatible(&dim_bounds, &f, &g));
    }

    #[test]
    fn test_dim_compatible_partial_bounds() {
        // Only target has bound, source unconstrained => compatible
        let mut dim_bounds: HashMap<String, usize> = HashMap::new();
        dim_bounds.insert("B".into(), 2);
        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "X", "C", "test"); // Different source
        assert!(dim_compatible(&dim_bounds, &f, &g));
    }

    #[test]
    fn test_dim_compatible_different_types_same_dim() {
        // Different junction types but both have same dim => compatible
        // (This tests the case where f.target != g.source but both are bounded)
        let mut dim_bounds: HashMap<String, usize> = HashMap::new();
        dim_bounds.insert("B".into(), 2);
        dim_bounds.insert("X".into(), 2);
        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "X", "C", "test");
        // f targets B (dim 2), g sources X (dim 2) => compatible
        assert!(dim_compatible(&dim_bounds, &f, &g));
    }

    // --- Gluing Compatibility Tests ---

    #[test]
    fn test_gluing_compatible_non_product() {
        // Non-product types are always gluing-compatible
        let mut objects: HashMap<String, CatObject> = HashMap::new();
        objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "B".into(),
            CatObject {
                name: "B".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "C".into(),
            CatObject {
                name: "C".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        let f = make_entry("f", "f", "A", "B", "test");
        let g = make_entry("g", "g", "B", "C", "test");

        assert!(gluing_compatible(&objects, &f, &g));
    }

    #[test]
    fn test_gluing_compatible_matching_components() {
        // Product with matching components => compatible
        let mut objects: HashMap<String, CatObject> = HashMap::new();
        objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "AB".into(),
            CatObject {
                name: "AB".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into()],
            },
        );
        objects.insert(
            "C".into(),
            CatObject {
                name: "C".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> AB (Product{A,B}), g: AB (Product{A,B}) -> C
        // f's target components {A,B} covers g's source components {A,B}
        let f = make_entry("f", "f", "A", "AB", "test");
        let g = make_entry("g", "g", "AB", "C", "test");
        assert!(gluing_compatible(&objects, &f, &g));
    }

    #[test]
    fn test_gluing_incompatible_missing() {
        // f's target missing component required by g's source => incompatible
        let mut objects: HashMap<String, CatObject> = HashMap::new();
        objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "AB".into(),
            CatObject {
                name: "AB".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into()],
            },
        );
        objects.insert(
            "ABC".into(),
            CatObject {
                name: "ABC".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into(), "C".into()],
            },
        );
        objects.insert(
            "D".into(),
            CatObject {
                name: "D".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> AB (Product{A,B}), g: ABC (Product{A,B,C}) -> D
        // f's target {A,B} does NOT cover g's source {A,B,C} — missing C
        let f = make_entry("f", "f", "A", "AB", "test");
        let g = make_entry("g", "g", "ABC", "D", "test");
        assert!(!gluing_compatible(&objects, &f, &g));
    }

    #[test]
    fn test_gluing_compatible_superset() {
        // f's target is superset of g's source => compatible
        let mut objects: HashMap<String, CatObject> = HashMap::new();
        objects.insert(
            "A".into(),
            CatObject {
                name: "A".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );
        objects.insert(
            "ABC".into(),
            CatObject {
                name: "ABC".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into(), "C".into()],
            },
        );
        objects.insert(
            "AB".into(),
            CatObject {
                name: "AB".into(),
                kind: ObjectKind::Product,
                components: vec!["A".into(), "B".into()],
            },
        );
        objects.insert(
            "D".into(),
            CatObject {
                name: "D".into(),
                kind: ObjectKind::Primitive,
                components: vec![],
            },
        );

        // f: A -> ABC (Product{A,B,C}), g: AB (Product{A,B}) -> D
        // f's target {A,B,C} covers g's source {A,B} => compatible
        let f = make_entry("f", "f", "A", "ABC", "test");
        let g = make_entry("g", "g", "AB", "D", "test");
        assert!(gluing_compatible(&objects, &f, &g));
    }

    #[test]
    fn test_gluing_unknown_junction_type() {
        // Unknown junction type => unconstrained => compatible
        let objects: HashMap<String, CatObject> = HashMap::new();
        let f = make_entry("f", "f", "A", "Unknown", "test");
        let g = make_entry("g", "g", "Unknown", "C", "test");
        assert!(gluing_compatible(&objects, &f, &g));
    }
}
