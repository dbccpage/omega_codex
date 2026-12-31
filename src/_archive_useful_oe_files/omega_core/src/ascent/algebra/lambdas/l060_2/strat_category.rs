//! --- yaml
//! title: strat_category
//! file_name: strat_category.rs
//! status: Coal
//! invariance_level: Tier 5
//! logic_system: Stratigraphic Category (Walther's Law as Functorial Composition)
//! substrate: Rust
//! version: 2
//! ---
//! # Problem 6 — The Stratigraphic Category
//!
//! Objects in **Strat** are stratigraphic columns: totally ordered sets of
//! facies strings. Morphisms are order-preserving local embeddings that
//! correlate time-synchronous markers between columns, satisfying functorial
//! composition (transitivity of temporal correlation).
//!
//! Extinction and unconformity are modelled as structural omissions in the
//! ordered sequence. The category axiom `C₁ → C₂, C₂ → C₃ ⟹ C₁ → C₃`
//! encodes the fact that temporal correlation is transitive.
//!
//! Tower bridges:
//!   down -> L020 (morphism: Arrow, composition)
//!   down -> L161 (FiniteCategory, validate_category)
//!   up   -> L060_2/strat_sheaf (sheaf on Strat)

use crate::ascent::algebra::lambdas::l161::structcat::{
    validate_category, FiniteCategory, LawViolation,
};
use std::collections::BTreeMap;

// ─── Facies ────────────────────────────────────────────────────────────

/// A single facies unit in a stratigraphic column.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Facies {
    /// Index in the column (0 = oldest/bottom, increasing = younger/top).
    pub index: usize,
    /// Lithological label (e.g. "sandstone", "shale", "limestone").
    pub lithology: String,
}

// ─── StratColumn ───────────────────────────────────────────────────────

/// A stratigraphic column: a totally ordered sequence of facies strings.
///
/// The ordering is temporal (index 0 = oldest). Unconformities are
/// represented by gaps in the index sequence (missing indices).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StratColumn {
    pub name: String,
    /// Facies in stratigraphic order (ascending index = ascending time).
    pub facies: Vec<Facies>,
}

impl StratColumn {
    pub fn new(name: &str, lithologies: &[&str]) -> Self {
        Self {
            name: name.into(),
            facies: lithologies
                .iter()
                .enumerate()
                .map(|(i, &lith)| Facies {
                    index: i,
                    lithology: lith.into(),
                })
                .collect(),
        }
    }

    /// Introduce an unconformity by removing facies at specified indices.
    pub fn with_unconformity(self, removed_indices: &[usize]) -> Self {
        Self {
            facies: self
                .facies
                .into_iter()
                .filter(|f| !removed_indices.contains(&f.index))
                .collect(),
            ..self
        }
    }

    /// Number of preserved facies units.
    pub fn preserved_count(&self) -> usize {
        self.facies.len()
    }
}

// ─── StratMorphism ─────────────────────────────────────────────────────

/// A morphism in **Strat**: an order-preserving partial embedding
/// from one column to another, correlating time-synchronous markers.
///
/// `mapping[i] = j` means facies at index `i` in the source column
/// correlates to facies at index `j` in the target column.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StratMorphism {
    pub name: String,
    pub source: String,
    pub target: String,
    /// Partial embedding: source facies index → target facies index.
    pub mapping: BTreeMap<usize, usize>,
}

impl StratMorphism {
    /// Verify this morphism is order-preserving:
    /// if i₁ < i₂ and both are mapped, then mapping(i₁) < mapping(i₂).
    pub fn is_order_preserving(&self) -> bool {
        let entries: Vec<_> = self.mapping.iter().collect();
        entries.windows(2).all(|w| w[0].1 < w[1].1)
    }

    /// Compose two morphisms: `other ∘ self` (self first, then other).
    /// Returns `None` if types don't align or order is violated.
    pub fn compose(&self, other: &StratMorphism) -> Option<StratMorphism> {
        (self.target == other.source)
            .then(|| {
                let composed_mapping: BTreeMap<usize, usize> = self
                    .mapping
                    .iter()
                    .filter_map(|(&src, &mid)| other.mapping.get(&mid).map(|&tgt| (src, tgt)))
                    .collect();
                StratMorphism {
                    name: format!("{}∘{}", other.name, self.name),
                    source: self.source.clone(),
                    target: other.target.clone(),
                    mapping: composed_mapping,
                }
            })
            .filter(|m| m.is_order_preserving())
    }

    /// Identity morphism on a column.
    pub fn identity(col: &StratColumn) -> Self {
        Self {
            name: format!("id_{}", col.name),
            source: col.name.clone(),
            target: col.name.clone(),
            mapping: col.facies.iter().map(|f| (f.index, f.index)).collect(),
        }
    }
}

// ─── Tower Bridge: Strat → L161 FiniteCategory ────────────────────────

/// Verdict on whether a collection of columns and morphisms forms a valid
/// category **Strat**, verified via L161 `validate_category`.
#[derive(Debug, Clone)]
pub struct StratCategoryVerdict {
    pub num_objects: usize,
    pub num_morphisms: usize,
    pub all_order_preserving: bool,
    pub l161_violations: Vec<LawViolation>,
    pub is_valid_category: bool,
}

/// Lift a set of StratColumns and StratMorphisms into an L161 FiniteCategory,
/// then verify category laws via the Tower primitive `validate_category`.
///
/// This is the canonical bridge: Strat → L161.
pub fn verify_strat_category(
    columns: &[StratColumn],
    morphisms: &[StratMorphism],
) -> StratCategoryVerdict {
    let all_order_preserving = morphisms.iter().all(|m| m.is_order_preserving());

    // Lift into L161 FiniteCategory
    let cat = lift_to_finite_category(columns, morphisms);

    // Delegate law verification to L161
    let violations = validate_category(&cat);

    StratCategoryVerdict {
        num_objects: columns.len(),
        num_morphisms: morphisms.len(),
        all_order_preserving,
        is_valid_category: all_order_preserving && violations.is_empty(),
        l161_violations: violations,
    }
}

/// Lift stratigraphic columns and morphisms into an L161 `FiniteCategory`.
///
/// Objects = column names, morphisms = strat morphisms (including identities).
/// Composition table built by composing all composable pairs.
fn lift_to_finite_category(columns: &[StratColumn], morphisms: &[StratMorphism]) -> FiniteCategory {
    let mut cat = FiniteCategory::default();

    // Add objects (columns)
    columns.iter().for_each(|col| cat.add_object(&col.name));

    // Add non-identity morphisms
    morphisms
        .iter()
        .filter(|m| !m.name.starts_with("id_"))
        .for_each(|m| cat.add_morphism(&m.name, &m.source, &m.target));

    // Build composition table: for all composable pairs, record composition
    morphisms
        .iter()
        .flat_map(|f| morphisms.iter().map(move |g| (f, g)))
        .filter(|(f, g)| f.target == g.source)
        .filter_map(|(f, g)| f.compose(g).map(|fg| (f, g, fg)))
        .for_each(|(f, g, fg)| {
            // Ensure the composite morphism exists in the category
            let composite_name = morphisms
                .iter()
                .find(|m| m.mapping == fg.mapping && m.source == fg.source && m.target == fg.target)
                .map(|m| m.name.clone())
                .unwrap_or_else(|| fg.name.clone());

            // If the composite is an identity, use the identity name
            let result_name = columns
                .iter()
                .find(|c| c.name == fg.source && fg.source == fg.target)
                .and_then(|c| {
                    let id = StratMorphism::identity(c);
                    (id.mapping == fg.mapping).then(|| id.name)
                })
                .unwrap_or(composite_name);

            cat.set_composition(&f.name, &g.name, &result_name);
        });

    cat
}

// ─── Tests ─────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;

    fn make_three_columns() -> (StratColumn, StratColumn, StratColumn) {
        // Column A: full section
        let a = StratColumn::new("A", &["sandstone", "shale", "limestone", "dolomite"]);
        // Column B: missing one unit (unconformity)
        let b = StratColumn::new("B", &["sandstone", "limestone", "dolomite"]);
        // Column C: partial overlap
        let c = StratColumn::new("C", &["limestone", "dolomite", "evaporite"]);
        (a, b, c)
    }

    #[test]
    fn test_identity_morphism() {
        let col = StratColumn::new("X", &["a", "b", "c"]);
        let id = StratMorphism::identity(&col);
        assert!(id.is_order_preserving());
        assert_eq!(id.mapping.len(), 3);
        assert_eq!(id.mapping[&0], 0);
        assert_eq!(id.mapping[&2], 2);
    }

    #[test]
    fn test_order_preserving_morphism() {
        let m = StratMorphism {
            name: "f".into(),
            source: "A".into(),
            target: "B".into(),
            mapping: [(0, 0), (2, 1), (3, 2)].into_iter().collect(),
        };
        assert!(m.is_order_preserving());
    }

    #[test]
    fn test_non_order_preserving_rejected() {
        let m = StratMorphism {
            name: "bad".into(),
            source: "A".into(),
            target: "B".into(),
            mapping: [(0, 2), (1, 0)].into_iter().collect(), // 0<1 but 2>0
        };
        assert!(!m.is_order_preserving());
    }

    #[test]
    fn test_composition_transitive_correlation() {
        let (_a, _b, _c) = make_three_columns();

        // f: A → B correlates {0→0, 2→1, 3→2} (skipping shale at index 1)
        let f = StratMorphism {
            name: "f".into(),
            source: "A".into(),
            target: "B".into(),
            mapping: [(0, 0), (2, 1), (3, 2)].into_iter().collect(),
        };
        // g: B → C correlates {1→0, 2→1}
        let g = StratMorphism {
            name: "g".into(),
            source: "B".into(),
            target: "C".into(),
            mapping: [(1, 0), (2, 1)].into_iter().collect(),
        };

        let gf = f.compose(&g).expect("composition should succeed");
        assert_eq!(gf.source, "A");
        assert_eq!(gf.target, "C");
        // A index 2 → B index 1 → C index 0
        // A index 3 → B index 2 → C index 1
        assert_eq!(gf.mapping[&2], 0);
        assert_eq!(gf.mapping[&3], 1);
        assert!(gf.is_order_preserving());
    }

    #[test]
    fn test_identity_law() {
        let col = StratColumn::new("X", &["a", "b", "c"]);
        let id = StratMorphism::identity(&col);
        let f = StratMorphism {
            name: "f".into(),
            source: "X".into(),
            target: "X".into(),
            mapping: [(0, 0), (1, 1), (2, 2)].into_iter().collect(),
        };

        let left = id.compose(&f).unwrap();
        let right = f.compose(&id).unwrap();
        assert_eq!(left.mapping, f.mapping);
        assert_eq!(right.mapping, f.mapping);
    }

    #[test]
    fn test_unconformity_reduces_section() {
        let col = StratColumn::new("X", &["a", "b", "c", "d"]);
        let eroded = col.with_unconformity(&[1, 2]);
        assert_eq!(eroded.preserved_count(), 2);
        assert_eq!(eroded.facies[0].lithology, "a");
        assert_eq!(eroded.facies[1].lithology, "d");
    }

    #[test]
    fn test_verify_strat_category_valid() {
        let (a, b, c) = make_three_columns();
        let f = StratMorphism {
            name: "f".into(),
            source: "A".into(),
            target: "B".into(),
            mapping: [(0, 0), (2, 1), (3, 2)].into_iter().collect(),
        };
        let g = StratMorphism {
            name: "g".into(),
            source: "B".into(),
            target: "C".into(),
            mapping: [(1, 0), (2, 1)].into_iter().collect(),
        };
        let gf = f.compose(&g).unwrap();

        let id_a = StratMorphism::identity(&a);
        let id_b = StratMorphism::identity(&b);
        let id_c = StratMorphism::identity(&c);

        let verdict = verify_strat_category(&[a, b, c], &[id_a, id_b, id_c, f, g, gf]);

        assert!(verdict.all_order_preserving);
        assert!(
            verdict.is_valid_category,
            "L161 violations: {:?}",
            verdict.l161_violations
        );
    }

    #[test]
    fn test_type_mismatch_blocks_composition() {
        let f = StratMorphism {
            name: "f".into(),
            source: "A".into(),
            target: "B".into(),
            mapping: [(0, 0)].into_iter().collect(),
        };
        let h = StratMorphism {
            name: "h".into(),
            source: "C".into(),
            target: "D".into(),
            mapping: [(0, 0)].into_iter().collect(),
        };
        assert!(f.compose(&h).is_none());
    }

    #[test]
    fn test_lift_to_finite_category_structure() {
        let col_a = StratColumn::new("A", &["x", "y"]);
        let col_b = StratColumn::new("B", &["x", "y"]);
        let id_a = StratMorphism::identity(&col_a);
        let id_b = StratMorphism::identity(&col_b);
        let f = StratMorphism {
            name: "f".into(),
            source: "A".into(),
            target: "B".into(),
            mapping: [(0, 0), (1, 1)].into_iter().collect(),
        };

        let cat = lift_to_finite_category(&[col_a, col_b], &[id_a, id_b, f]);
        assert_eq!(cat.num_objects(), 2);
        // 3 morphisms: id_A, id_B, f
        assert_eq!(cat.num_morphisms(), 3);
    }
}
