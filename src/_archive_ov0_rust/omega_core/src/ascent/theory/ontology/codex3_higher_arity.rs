//! CODEX-3: Category / Higher-Arity Structure (Analyst Role)
//!
//! Analyzes the categorical layer of an ATP module — counting
//! objects, morphisms, and higher-arity structures (functors,
//! natural transformations, adjunctions). Computes category-theoretic
//! metrics: morphism density, functor-to-category ratio, arity spectrum.

use crate::compiler::parser::{AtpModule, Declaration};

/// Category-theoretic analysis from the Analyst perspective.
#[derive(Debug, Clone, Default)]
pub struct CategoryAnalysis {
    /// Number of 0-cells (objects): manifolds + category objects.
    pub object_count: usize,
    /// Number of 1-cells (arrows): morphisms + operators.
    pub arrow_count: usize,
    /// Number of 2-cells (transformations): functors + natural transformations.
    pub two_cell_count: usize,
    /// Number of 3-cells (meta): adjunctions.
    pub three_cell_count: usize,
    /// Maximum categorical arity present (0=objects only, 1=arrows, 2=functors, 3=adjunctions).
    pub max_arity: u8,
    /// Arrow density: arrows / objects (how connected the categorical structure is).
    pub arrow_density: f64,
    /// Higher-arity ratio: (2-cells + 3-cells) / (0-cells + 1-cells).
    pub higher_arity_ratio: f64,
}

/// Analyze the categorical structure of an ATP module.
///
/// CODEX-3 (Analyst): category / higher-arity structure.
pub fn analyze_category_structure(module: &AtpModule) -> CategoryAnalysis {
    let mut ca = CategoryAnalysis::default();

    module.declarations.iter().for_each(|decl| match decl {
        Declaration::Manifold(_) => ca.object_count += 1,
        Declaration::Category(c) => ca.object_count += c.objects.len().max(1),
        Declaration::Sheaf(_)
        | Declaration::Presheaf(_)
        | Declaration::Bundle(_)
        | Declaration::Topos(_)
        | Declaration::Operad(_) => ca.object_count += 1,
        Declaration::Morphism(_)
        | Declaration::Operator(_)
        | Declaration::Orbit(_)
        | Declaration::Cohomology(_) => ca.arrow_count += 1,
        Declaration::Functor(_) | Declaration::NaturalTransformation(_) => ca.two_cell_count += 1,
        Declaration::Adjunction(_) => ca.three_cell_count += 1,
        Declaration::Tensor(_) | Declaration::Network(_) | Declaration::Deploy(_) => {}
    });

    // Max arity.
    ca.max_arity = if ca.three_cell_count > 0 {
        3
    } else if ca.two_cell_count > 0 {
        2
    } else if ca.arrow_count > 0 {
        1
    } else {
        0
    };

    // Arrow density.
    ca.arrow_density = if ca.object_count > 0 {
        ca.arrow_count as f64 / ca.object_count as f64
    } else {
        0.0
    };

    // Higher-arity ratio.
    let lower = ca.object_count + ca.arrow_count;
    ca.higher_arity_ratio = if lower > 0 {
        (ca.two_cell_count + ca.three_cell_count) as f64 / lower as f64
    } else {
        0.0
    };

    ca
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
        let ca = analyze_category_structure(&module);
        assert_eq!(ca.max_arity, 0);
        assert_eq!(ca.object_count, 0);
    }

    #[test]
    fn test_manifold_and_morphism() {
        let src = "\
            manifold A : Dim(2) where\n  section x : A\n  proof p : ok\n\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let ca = analyze_category_structure(&module);
        assert_eq!(ca.object_count, 1);
        assert_eq!(ca.arrow_count, 1);
        assert_eq!(ca.max_arity, 1);
        assert!((ca.arrow_density - 1.0).abs() < 1e-9);
    }

    #[test]
    fn test_higher_arity() {
        let src = "\
            manifold M : Dim(1) where\n  section x : M\n  proof p : ok\n\
            functor F : C -> D where\n  object A -> B\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let ca = analyze_category_structure(&module);
        assert_eq!(ca.two_cell_count, 1);
        assert_eq!(ca.max_arity, 2);
    }
}
