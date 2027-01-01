//! ENC-2: Representational Systems
//!
//! Domain: algebraic, geometric, analytic, computational, linguistic,
//! Russian-language, multimodal.
//!
//! Classifies an ATP module's declarations by representation kind and
//! enables switching between algebraic/geometric/analytic views of the
//! same mathematical object.

use crate::compiler::parser::{AtpModule, Declaration};

/// The seven representation kinds from ENC-2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RepresentationKind {
    /// Groups, rings, morphisms, operators — algebraic structure.
    Algebraic,
    /// Manifolds, bundles, Riemannian — geometric structure.
    Geometric,
    /// Sheaves, presheaves, cohomology — analytic/sheaf-theoretic.
    Analytic,
    /// Networks, deploys, tensors — computational/operational.
    Computational,
    /// Functors, natural transformations, categories — linguistic/structural.
    Linguistic,
    /// Reserved for Russian-language fusion (Luda's domain).
    RussianLanguage,
    /// Multi-domain declarations spanning multiple kinds.
    Multimodal,
}

/// Profile of representation kinds in an ATP module.
#[derive(Debug, Clone, Default)]
pub struct RepresentationalProfile {
    pub algebraic: usize,
    pub geometric: usize,
    pub analytic: usize,
    pub computational: usize,
    pub linguistic: usize,
    pub multimodal: usize,
    /// Dominant representation kind.
    pub dominant: Option<RepresentationKind>,
    /// Total declarations classified.
    pub total: usize,
}

/// Classify a declaration into its primary representation kind.
fn classify_declaration(decl: &Declaration) -> RepresentationKind {
    match decl {
        // Geometric: manifolds, bundles
        Declaration::Manifold(_) | Declaration::Bundle(_) => RepresentationKind::Geometric,
        // Algebraic: morphisms, operators, orbits, adjunctions, operads
        Declaration::Morphism(_)
        | Declaration::Operator(_)
        | Declaration::Orbit(_)
        | Declaration::Adjunction(_)
        | Declaration::Operad(_) => RepresentationKind::Algebraic,
        // Analytic: sheaves, presheaves, cohomology, topos
        Declaration::Sheaf(_)
        | Declaration::Presheaf(_)
        | Declaration::Cohomology(_)
        | Declaration::Topos(_) => RepresentationKind::Analytic,
        // Computational: networks, deploys, tensors
        Declaration::Network(_) | Declaration::Deploy(_) | Declaration::Tensor(_) => {
            RepresentationKind::Computational
        }
        // Linguistic: functors, natural transformations, categories
        Declaration::Functor(_)
        | Declaration::NaturalTransformation(_)
        | Declaration::Category(_) => RepresentationKind::Linguistic,
    }
}

/// Classify all declarations in an ATP module by representation kind.
///
/// Corresponds to ENC-2 (representational systems). Enables switching
/// between algebraic/geometric/analytic views of the same object.
pub fn classify_representations(module: &AtpModule) -> RepresentationalProfile {
    let mut profile = RepresentationalProfile::default();

    module.declarations.iter().for_each(|decl| {
        profile.total += 1;
        match classify_declaration(decl) {
            RepresentationKind::Algebraic => profile.algebraic += 1,
            RepresentationKind::Geometric => profile.geometric += 1,
            RepresentationKind::Analytic => profile.analytic += 1,
            RepresentationKind::Computational => profile.computational += 1,
            RepresentationKind::Linguistic => profile.linguistic += 1,
            RepresentationKind::RussianLanguage | RepresentationKind::Multimodal => {
                profile.multimodal += 1;
            }
        }
    });

    // Determine dominant kind.
    let counts = [
        (RepresentationKind::Algebraic, profile.algebraic),
        (RepresentationKind::Geometric, profile.geometric),
        (RepresentationKind::Analytic, profile.analytic),
        (RepresentationKind::Computational, profile.computational),
        (RepresentationKind::Linguistic, profile.linguistic),
    ];
    profile.dominant = counts.iter().max_by_key(|(_, c)| c).map(|(k, _)| *k);

    profile
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_geometric_dominant() {
        let src = "manifold A : Dim(3) where\n  section x : A\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let profile = classify_representations(&module);
        assert_eq!(profile.geometric, 1);
        assert_eq!(profile.dominant, Some(RepresentationKind::Geometric));
    }

    #[test]
    fn test_algebraic_dominant() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            morphism g : B -> C where\n  g(x) = h(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let profile = classify_representations(&module);
        assert_eq!(profile.algebraic, 2);
        assert_eq!(profile.dominant, Some(RepresentationKind::Algebraic));
    }

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let profile = classify_representations(&module);
        assert_eq!(profile.total, 0);
    }
}
