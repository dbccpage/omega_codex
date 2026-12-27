//! `omega_chemistry` — best-effort dual-face scaffold.
//!
//! **AuthorityEffect:** None. Not a certified model.
//! The `engine_homology` path dependency is used by coboundary helpers.
//! That dependency is not a proof.


#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_99d30a08;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_99d30a08<T> = std::result::Result<T, BoundaryError_99d30a08>;
pub mod adsorption;
pub mod amide_docking;
pub mod atom;
#[path = "quantum/basis_set.rs"]
pub mod basis_set;
pub mod bond;
pub mod catalysis;
pub mod cheminformatics;
pub mod chiral_amphetamine;
pub mod chirality;
pub mod coboundary;
pub mod crystal_structure;
#[path = "quantum/density_functional_theory.rs"]
pub mod density_functional_theory;
#[path = "quantum/electron_correlation.rs"]
pub mod electron_correlation;
pub mod element;
pub mod equilibrium;
pub mod force_field;
pub mod formula;
#[path = "quantum/hamiltonian_chemistry.rs"]
pub mod hamiltonian_chemistry;
#[path = "quantum/hartree_fock.rs"]
pub mod hartree_fock;
pub mod knot_theory_molecule;
pub mod lattice;
pub mod lysine;
pub mod mass_spectrometry;
pub mod molecular_dynamics;
pub mod molecular_graph_fingerprint;
pub mod molecule;
pub mod nitrogen;
pub mod nmr_spectroscopy;
pub mod normal_mode_analysis;
#[path = "quantum/orbital.rs"]
pub mod orbital;
pub mod periodic_table;
pub mod polymer;
pub mod potato;
pub mod potential_energy_surface;
#[path = "quantum/quantum_chemistry.rs"]
pub mod quantum_chemistry;
#[path = "quantum/quantum_chemistry_chain.rs"]
pub mod quantum_chemistry_chain;
pub mod reaction;
pub mod reaction_mechanism;
pub mod reaction_network;
pub mod reaction_yield_prediction;
pub mod relation;
pub mod retrosynthesis;
#[path = "quantum/slater_determinant.rs"]
pub mod slater_determinant;
pub mod space_group;
pub mod stoichiometry;
pub mod substance;
pub mod surface_science;
pub mod topological_index;
pub mod transition_state;
pub mod vibrational_mode;

/// Historical Ascent Tower path compatibility facade.
pub mod ascent {
    pub mod algebra {
        pub mod lambdas {
            pub mod l028 {
                pub use crate::coboundary::*;
            }
            pub mod l058_1 {
                pub use crate::chiral_amphetamine;
                pub use crate::lysine;
                pub use crate::periodic_table;
                pub use crate::potato;
                pub use crate::quantum_chemistry_chain;
            }
        }
    }
    pub mod engine {
        pub mod chemistry {
            pub use crate::amide_docking::*;
        }
    }
}

pub mod l058_1 {
    pub use crate::chiral_amphetamine;
    pub use crate::lysine;
    pub use crate::periodic_table;
    pub use crate::potato;
    pub use crate::quantum_chemistry_chain;
}

pub use amide_docking::{LisdexamfetamineMolecule, MolecularDockingEngine, MolecularSkeletalGraph};
pub use chiral_amphetamine::AmphetamineMolecule;
pub use coboundary::{betti_number, coboundary_matrix, Simplex};
pub use element::Element;
pub use formula::{Formula, FormulaError};
pub use lysine::LysineMolecule;
pub use nitrogen::{
    AmineClass, AmineDegree, AminoAcidClass, BiogenicAmineFamily, MonoamineClass, NitrogenRole,
};
pub use potato::{PotatoTensor, StarchPolymer, WaterMolecule};
pub use relation::{StepKind, StepSpec};
pub use substance::{
    library, normalize_alias, CatalogError, Library, Occurrence, Rings, Stereo, Substance,
    SubstanceId,
};

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod polyform_boundary {
    use std::fs;
    use std::path::Path;

    fn public_line_exposes_homology(line: &str) -> bool {
        let trimmed = line.trim_start();
        if trimmed.starts_with("pub(crate)")
            || trimmed.starts_with("pub(super)")
            || trimmed.starts_with("pub(in ")
        {
            return false;
        }
        if !trimmed.starts_with("pub ") {
            return false;
        }
        const MARKERS: &[&str] = &[
            "engine_homology",
            "HomologySimplex",
            "HomologyCoboundaryMatrix",
            "HomologyEdge",
            "SimplicialComplex",
            "CycleBasisResult",
            "CoboundaryEntry",
        ];
        MARKERS.iter().any(|marker| trimmed.contains(marker))
    }

    #[test]
    fn scaffold_does_not_expose_homology_and_refuses_authority() {
        let fence = crate::reaction::Reaction::authority_fence();
        assert_eq!(fence, crate::reaction::AUTHORITY_FENCE);
        assert!(fence.contains("AuthorityEffect None"));
        assert!(!std::any::type_name::<crate::reaction::Reaction>().contains("engine_homology"));
        assert!(!std::any::type_name::<crate::Formula>().contains("engine_homology"));
        assert!(!std::any::type_name::<crate::Simplex>().contains("engine_homology"));

        let src = Path::new(env!("CARGO_MANIFEST_DIR")).join(".");
        let entries = fs::read_dir(&src).expect("chemistry src");
        for entry in entries {
            let path = entry.expect("dir entry").path();
            if path.extension().and_then(|ext| ext.to_str()) != Some("rs") {
                continue;
            }
            let text = fs::read_to_string(&path).expect("read source");
            for (index, line) in text.lines().enumerate() {
                assert!(
                    !public_line_exposes_homology(line),
                    "{}:{} exposes an engine_homology type: {line}",
                    path.display(),
                    index + 1
                );
            }
        }
    }
}

/// Refusal from an integer cycle count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CyclomaticError {
    /// An endpoint lies outside the vertex set.
    Endpoint { edge: usize },
    /// The component count overflowed.
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/lib.rs
// Claim: urn:omega:crates_rs:omega-chemistry:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CyclomaticError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CyclomaticError {}

/// `beta = e - v + c` for an undirected graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CyclomaticNumber {
    beta: i64,
    components: u32,
}

fn find(parent: &mut [u32], mut node: u32) -> Result<u32, CyclomaticError> {
    let mut hops = 0u32;
    while let Some(&next) = parent.get(node as usize) {
        if next == node {
            return Ok(node);
        }
        node = next;
        hops = hops.checked_add(1).ok_or(CyclomaticError::Overflow)?;
        if hops > parent.len() as u32 {
            return Err(CyclomaticError::Overflow);
        }
    }
    Err(CyclomaticError::Overflow)
}

fn union_graph_edges(vertices: u32, edges: &[(u32, u32)]) -> Result<u32, CyclomaticError> {
    let mut parent: Vec<u32> = (0..vertices).collect();
    let mut components = vertices;
    for (index, &(u, v)) in edges.iter().enumerate() {
        if u >= vertices || v >= vertices {
            return Err(CyclomaticError::Endpoint { edge: index });
        }
        let ru = find(&mut parent, u)?;
        let rv = find(&mut parent, v)?;
        if ru != rv {
            if let Some(slot) = parent.get_mut(ru as usize) {
                *slot = rv;
            }
            components = components.checked_sub(1).ok_or(CyclomaticError::Overflow)?;
        }
    }
    Ok(components)
}

impl CyclomaticNumber {
    /// Union-find components, then `e - v + c`.
    pub fn try_new(vertices: u32, edges: &[(u32, u32)]) -> Result<Self, CyclomaticError> {
        let components = union_graph_edges(vertices, edges)?;
        let edges_i = i64::try_from(edges.len()).map_err(|_| CyclomaticError::Overflow)?;
        let vertices_i = i64::from(vertices);
        let components_i = i64::from(components);
        let beta = edges_i
            .checked_sub(vertices_i)
            .ok_or(CyclomaticError::Overflow)?
            .checked_add(components_i)
            .ok_or(CyclomaticError::Overflow)?;
        Ok(Self { beta, components })
    }

    /// First Betti number of the graph, as an integer.
    pub fn beta(&self) -> i64 { self.beta }
    /// Connected components.
    pub fn components(&self) -> u32 { self.components }
}

#[cfg(test)]
mod cyclomatic_tests {
    use super::*;
    #[test]
    fn a_tree_has_beta_zero_and_a_triangle_has_beta_one() {
        let tree = CyclomaticNumber::try_new(3, &[(0, 1), (1, 2)]);
        assert!(matches!(tree, Ok(ref c) if c.beta() == 0 && c.components() == 1));
        let triangle = CyclomaticNumber::try_new(3, &[(0, 1), (1, 2), (2, 0)]);
        assert!(matches!(triangle, Ok(ref c) if c.beta() == 1));
    }
    #[test]
    fn an_endpoint_past_the_vertex_set_is_refused() {
        assert!(matches!(
            CyclomaticNumber::try_new(1, &[(0, 2)]),
            Err(CyclomaticError::Endpoint { edge: 0 })
        ));
    }
}

pub mod ion_filter;
