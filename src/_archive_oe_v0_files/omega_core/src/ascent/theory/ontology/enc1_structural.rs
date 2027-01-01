//! ENC-1: Structural Foundations
//!
//! Domain: invariants, symmetries, equivalence classes, embeddings, morphisms, adjunctions.
//! Wires to kernels k01-k07.
//!
//! Extracts structural foundation metrics from an `AtpModule`:
//! declaration counts by kind, proof coverage, adjunction completeness.

use crate::compiler::parser::{AtpModule, Declaration};

/// Structural foundation extracted from an ATP module.
#[derive(Debug, Clone, Default)]
pub struct StructuralFoundation {
    /// Count of manifold declarations (0-simplices).
    pub manifold_count: usize,
    /// Count of morphism declarations (1-simplices / arrows).
    pub morphism_count: usize,
    /// Count of sheaf declarations.
    pub sheaf_count: usize,
    /// Count of adjunction declarations (dualities).
    pub adjunction_count: usize,
    /// Count of orbit declarations (blessed cycles).
    pub orbit_count: usize,
    /// Count of functor declarations.
    pub functor_count: usize,
    /// Count of natural transformation declarations.
    pub natural_transformation_count: usize,
    /// Count of category declarations.
    pub category_count: usize,
    /// Count of cohomology declarations.
    pub cohomology_count: usize,
    /// Count of operator declarations.
    pub operator_count: usize,
    /// Count of tensor declarations.
    pub tensor_count: usize,
    /// Count of bundle declarations.
    pub bundle_count: usize,
    /// Count of topos declarations.
    pub topos_count: usize,
    /// Count of presheaf declarations.
    pub presheaf_count: usize,
    /// Count of operad declarations.
    pub operad_count: usize,
    /// Count of network declarations.
    pub network_count: usize,
    /// Count of deploy declarations.
    pub deploy_count: usize,
    /// Total number of declarations.
    pub total_declarations: usize,
    /// Total number of proof blocks across all declarations.
    pub total_proofs: usize,
    /// Proof coverage ratio: proofs / declarations that require proofs.
    pub proof_coverage: f64,
    /// Number of unique type names referenced across all declarations.
    pub unique_type_count: usize,
}

/// Extract the structural foundation of an ATP module.
///
/// Corresponds to ENC-1 (invariants, symmetries, equivalence classes,
/// embeddings, morphisms, adjunctions). Wires to k01-k07 kernels.
pub fn extract_structural_foundation(module: &AtpModule) -> StructuralFoundation {
    let mut sf = StructuralFoundation::default();

    let mut proof_bearing_decls = 0usize;
    let mut type_names = std::collections::HashSet::new();

    module.declarations.iter().for_each(|decl| {
        sf.total_declarations += 1;
        match decl {
            Declaration::Manifold(m) => {
                sf.manifold_count += 1;
                sf.total_proofs += m.proofs.len();
                proof_bearing_decls += 1;
                type_names.insert(m.name.clone());
            }
            Declaration::Morphism(m) => {
                sf.morphism_count += 1;
                sf.total_proofs += m.proofs.len();
                proof_bearing_decls += 1;
                type_names.insert(m.source.base_name().to_string());
                type_names.insert(m.target.base_name().to_string());
            }
            Declaration::Sheaf(s) => {
                sf.sheaf_count += 1;
                sf.total_proofs += s.proofs.len();
                proof_bearing_decls += 1;
                type_names.insert(s.name.clone());
            }
            Declaration::Adjunction(a) => {
                sf.adjunction_count += 1;
                // Unit and counit count as proofs.
                sf.total_proofs += 2;
                proof_bearing_decls += 1;
                type_names.insert(a.left.source.base_name().to_string());
                type_names.insert(a.left.target.base_name().to_string());
                type_names.insert(a.right.source.base_name().to_string());
                type_names.insert(a.right.target.base_name().to_string());
            }
            Declaration::Tensor(t) => {
                sf.tensor_count += 1;
                sf.total_proofs += 1; // disjointness proof
                proof_bearing_decls += 1;
                t.params.iter().for_each(|p| {
                    type_names.insert(p.clone());
                });
            }
            Declaration::Orbit(o) => {
                sf.orbit_count += 1;
                sf.total_proofs += o.proofs.len();
                proof_bearing_decls += 1;
                type_names.insert(o.source.base_name().to_string());
                type_names.insert(o.target.base_name().to_string());
            }
            Declaration::Functor(f) => {
                sf.functor_count += 1;
                type_names.insert(f.source_cat.clone());
                type_names.insert(f.target_cat.clone());
            }
            Declaration::NaturalTransformation(nt) => {
                sf.natural_transformation_count += 1;
                type_names.insert(nt.source_functor.clone());
                type_names.insert(nt.target_functor.clone());
            }
            Declaration::Category(c) => {
                sf.category_count += 1;
                sf.total_proofs += c.proofs.len();
                proof_bearing_decls += 1;
                c.objects.iter().for_each(|obj| {
                    type_names.insert(obj.clone());
                });
            }
            Declaration::Cohomology(ch) => {
                sf.cohomology_count += 1;
                sf.total_proofs += ch.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Operator(op) => {
                sf.operator_count += 1;
                sf.total_proofs += op.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Bundle(b) => {
                sf.bundle_count += 1;
                sf.total_proofs += b.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Topos(t) => {
                sf.topos_count += 1;
                sf.total_proofs += t.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Presheaf(p) => {
                sf.presheaf_count += 1;
                sf.total_proofs += p.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Operad(o) => {
                sf.operad_count += 1;
                sf.total_proofs += o.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Network(n) => {
                sf.network_count += 1;
                n.nodes.iter().for_each(|node| {
                    type_names.insert(node.clone());
                });
            }
            Declaration::Deploy(_) => {
                sf.deploy_count += 1;
            }
        }
    });

    sf.unique_type_count = type_names.len();
    sf.proof_coverage = if proof_bearing_decls > 0 {
        sf.total_proofs as f64 / proof_bearing_decls as f64
    } else {
        1.0 // vacuously covered
    };

    sf
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let sf = extract_structural_foundation(&module);
        assert_eq!(sf.total_declarations, 0);
        assert_eq!(sf.proof_coverage, 1.0);
    }

    #[test]
    fn test_manifold_with_proof() {
        let tokens = tokenize("manifold M : Dim(3) where\n  section x : M\n  proof p : bounded");
        let module = parse(&tokens).unwrap();
        let sf = extract_structural_foundation(&module);
        assert_eq!(sf.manifold_count, 1);
        assert_eq!(sf.total_proofs, 1);
        assert_eq!(sf.total_declarations, 1);
        assert!(sf.proof_coverage >= 1.0);
    }

    #[test]
    fn test_mixed_declarations() {
        let src = "\
            manifold A : Dim(2) where\n  section x : A\n  proof p : ok\n\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof q : invertible\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let sf = extract_structural_foundation(&module);
        assert_eq!(sf.manifold_count, 1);
        assert_eq!(sf.morphism_count, 1);
        assert_eq!(sf.total_declarations, 2);
        assert!(sf.unique_type_count >= 2);
    }
}
