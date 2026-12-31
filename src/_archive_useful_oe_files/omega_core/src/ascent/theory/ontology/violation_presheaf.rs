//! --- yaml
//! title: Code Quality Violation Presheaf
//! lambda: L079
//! tower_address: ascent/lambdas/l079/violation_presheaf.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 39be487b6b814788b7513f4f29373ed60ec81b5cd40d0e1e9e914fcf9686a8b5
//! version: 2
//! ---

//! Implementation of the True Presheaf Structure in Sieve.
//!
//! Transforms flat code violation lists into F: P^op -> Vect,
//! where the Poset is the module dependency graph (import-induced),
//! and restriction maps define defect propagation.

use std::collections::{HashMap, HashSet};

/// Tracks quantities of logic/physics violations as vectors across modules.
#[derive(Debug, Clone, Default)]
pub struct DefectVector {
    pub violation_counts: HashMap<String, u32>,
}

impl DefectVector {
    pub fn new() -> Self {
        Self {
            violation_counts: HashMap::new(),
        }
    }

    pub fn add(&mut self, rule_id: &str, count: u32) {
        *self
            .violation_counts
            .entry(rule_id.to_string())
            .or_insert(0) += count;
    }

    /// L1 Norm for the defect vector.
    pub fn l1_norm(&self) -> u32 {
        self.violation_counts.values().sum()
    }
}

/// The base space (Poset) for the Code Category.
/// Edges represent module imports (A <- B implies A imports B).
#[derive(Debug, Clone)]
pub struct ModuleDependencyGraph {
    pub modules: HashSet<String>,
    /// Covering edges. (Importer, Imported)
    pub imports: Vec<(String, String)>,
}

impl Default for ModuleDependencyGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl ModuleDependencyGraph {
    pub fn new() -> Self {
        Self {
            modules: HashSet::new(),
            imports: Vec::new(),
        }
    }

    pub fn add_module(&mut self, name: &str) {
        self.modules.insert(name.to_string());
    }

    pub fn add_import(&mut self, importer: &str, imported: &str) {
        self.modules.insert(importer.to_string());
        self.modules.insert(imported.to_string());
        self.imports
            .push((importer.to_string(), imported.to_string()));
    }
}

/// Computes the presheaf topology over the dependency graph.
/// F: P^op -> Vect
pub struct ViolationPresheaf {
    pub graph: ModuleDependencyGraph,
    /// Local sections: maps module name to its isolated DefectVector.
    pub sections: HashMap<String, DefectVector>,
}

impl ViolationPresheaf {
    pub fn new(graph: ModuleDependencyGraph) -> Self {
        Self {
            graph,
            sections: HashMap::new(),
        }
    }

    pub fn set_local_section(&mut self, module: &str, vector: DefectVector) {
        self.sections.insert(module.to_string(), vector);
    }

    /// The import-induced restriction map r_{B,A}: F(B) -> F(A).
    /// Projects violations of the imported module into the importing module's vector space.
    pub fn restriction_map(&self, imported_vector: &DefectVector, _weight: f64) -> DefectVector {
        let mut projected = DefectVector::new();
        // Standard geometric constraint: defects flow upstream identically through imports.
        for (rule, count) in &imported_vector.violation_counts {
            projected.add(rule, *count);
        }
        projected
    }

    /// Evaluates the gluing condition across the module sheaf.
    /// Uses the formally defined L1 Coboundary Norm to calculate system-wide coherence limits.
    pub fn compute_coboundary_norm(&self) -> u32 {
        let mut total_defect = 0;

        for (importer, imported) in &self.graph.imports {
            let empty_vec = DefectVector::new();
            let val_importer = self.sections.get(importer).unwrap_or(&empty_vec);
            let val_imported = self.sections.get(imported).unwrap_or(&empty_vec);

            let restricted = self.restriction_map(val_imported, 1.0);

            // delta(s) = r_{imported, importer}(s(imported)) - s(importer)
            for (rule, r_count) in &restricted.violation_counts {
                // How much does the importer absorb vs original intent?
                let i_count = val_importer.violation_counts.get(rule).unwrap_or(&0);

                let delta = r_count.abs_diff(*i_count);

                total_defect += delta;
            }
        }

        total_defect
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // --- DefectVector Tests ---

    #[test]
    fn test_defect_vector_new_is_empty() {
        let dv = DefectVector::new();
        assert!(dv.violation_counts.is_empty());
        assert_eq!(dv.l1_norm(), 0);
    }

    #[test]
    fn test_defect_vector_add_accumulates() {
        let mut dv = DefectVector::new();
        dv.add("rule-001", 3);
        dv.add("rule-001", 2);
        dv.add("rule-002", 5);

        assert_eq!(dv.violation_counts.get("rule-001"), Some(&5));
        assert_eq!(dv.violation_counts.get("rule-002"), Some(&5));
        assert_eq!(dv.l1_norm(), 10);
    }

    #[test]
    fn test_defect_vector_l1_norm() {
        let mut dv = DefectVector::new();
        dv.add("a", 1);
        dv.add("b", 2);
        dv.add("c", 3);
        assert_eq!(dv.l1_norm(), 6);
    }

    // --- ModuleDependencyGraph Tests ---

    #[test]
    fn test_module_dependency_graph_new_is_empty() {
        let graph = ModuleDependencyGraph::new();
        assert!(graph.modules.is_empty());
        assert!(graph.imports.is_empty());
    }

    #[test]
    fn test_module_dependency_graph_add_module() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_module("core");
        graph.add_module("utils");

        assert!(graph.modules.contains("core"));
        assert!(graph.modules.contains("utils"));
        assert_eq!(graph.modules.len(), 2);
    }

    #[test]
    fn test_module_dependency_graph_add_import_creates_modules() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("main", "lib");

        // Both modules should be auto-added
        assert!(graph.modules.contains("main"));
        assert!(graph.modules.contains("lib"));
        assert_eq!(graph.imports.len(), 1);
        assert_eq!(graph.imports[0], ("main".to_string(), "lib".to_string()));
    }

    // --- ViolationPresheaf Tests ---

    #[test]
    fn test_presheaf_new_empty() {
        let graph = ModuleDependencyGraph::new();
        let presheaf = ViolationPresheaf::new(graph);
        assert!(presheaf.sections.is_empty());
    }

    #[test]
    fn test_presheaf_set_local_section() {
        let graph = ModuleDependencyGraph::new();
        let mut presheaf = ViolationPresheaf::new(graph);

        let mut dv = DefectVector::new();
        dv.add("lint-error", 5);
        presheaf.set_local_section("module_a", dv);

        assert!(presheaf.sections.contains_key("module_a"));
        assert_eq!(
            presheaf
                .sections
                .get("module_a")
                .unwrap()
                .violation_counts
                .get("lint-error"),
            Some(&5)
        );
    }

    #[test]
    fn test_restriction_map_preserves_defects() {
        let graph = ModuleDependencyGraph::new();
        let presheaf = ViolationPresheaf::new(graph);

        let mut imported_defects = DefectVector::new();
        imported_defects.add("error-A", 10);
        imported_defects.add("error-B", 20);

        // Restriction should flow defects upstream identically
        let restricted = presheaf.restriction_map(&imported_defects, 1.0);

        assert_eq!(restricted.violation_counts.get("error-A"), Some(&10));
        assert_eq!(restricted.violation_counts.get("error-B"), Some(&20));
        assert_eq!(restricted.l1_norm(), 30);
    }

    #[test]
    fn test_coboundary_norm_zero_when_consistent() {
        // Create a consistent presheaf: importer has same defects as imported
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("app", "lib");

        let mut presheaf = ViolationPresheaf::new(graph);

        let mut lib_defects = DefectVector::new();
        lib_defects.add("error-X", 5);
        presheaf.set_local_section("lib", lib_defects);

        let mut app_defects = DefectVector::new();
        app_defects.add("error-X", 5);
        presheaf.set_local_section("app", app_defects);

        // When importer matches imported, delta = 0
        assert_eq!(presheaf.compute_coboundary_norm(), 0);
    }

    #[test]
    fn test_coboundary_norm_nonzero_when_inconsistent() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("app", "lib");

        let mut presheaf = ViolationPresheaf::new(graph);

        let mut lib_defects = DefectVector::new();
        lib_defects.add("error-X", 10);
        presheaf.set_local_section("lib", lib_defects);

        let mut app_defects = DefectVector::new();
        app_defects.add("error-X", 3);
        presheaf.set_local_section("app", app_defects);

        // Delta = |10 - 3| = 7
        assert_eq!(presheaf.compute_coboundary_norm(), 7);
    }

    #[test]
    fn test_coboundary_norm_multiple_imports() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("main", "utils");
        graph.add_import("main", "core");

        let mut presheaf = ViolationPresheaf::new(graph);

        let mut utils_defects = DefectVector::new();
        utils_defects.add("err", 5);
        presheaf.set_local_section("utils", utils_defects);

        let mut core_defects = DefectVector::new();
        core_defects.add("err", 8);
        presheaf.set_local_section("core", core_defects);

        let mut main_defects = DefectVector::new();
        main_defects.add("err", 4);
        presheaf.set_local_section("main", main_defects);

        // Delta from utils: |5 - 4| = 1
        // Delta from core: |8 - 4| = 4
        // Total: 5
        assert_eq!(presheaf.compute_coboundary_norm(), 5);
    }

    #[test]
    fn test_coboundary_norm_missing_sections_treated_as_empty() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("app", "lib");

        let presheaf = ViolationPresheaf::new(graph);
        // No sections set — both default to empty

        assert_eq!(presheaf.compute_coboundary_norm(), 0);
    }

    #[test]
    fn test_single_module_no_imports() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_module("standalone");

        let mut presheaf = ViolationPresheaf::new(graph);
        let mut dv = DefectVector::new();
        dv.add("warning", 100);
        presheaf.set_local_section("standalone", dv);

        // No imports means no coboundary computation
        assert_eq!(presheaf.compute_coboundary_norm(), 0);
    }

    #[test]
    fn test_presheaf_with_chain_of_imports() {
        // A -> B -> C (chain)
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("A", "B");
        graph.add_import("B", "C");

        let mut presheaf = ViolationPresheaf::new(graph);

        let mut c_defects = DefectVector::new();
        c_defects.add("bug", 10);
        presheaf.set_local_section("C", c_defects);

        let mut b_defects = DefectVector::new();
        b_defects.add("bug", 8);
        presheaf.set_local_section("B", b_defects);

        let mut a_defects = DefectVector::new();
        a_defects.add("bug", 5);
        presheaf.set_local_section("A", a_defects);

        // A imports B: delta = |8 - 5| = 3
        // B imports C: delta = |10 - 8| = 2
        // Total: 5
        assert_eq!(presheaf.compute_coboundary_norm(), 5);
    }
}
