//! ENC-6: Cognitive & Pedagogical
//!
//! Domain: chunking, scaffolding, abstraction ladders, analogy,
//! curriculum sequencing.
//!
//! Ranks ATP declarations by pedagogical ordering — from foundational
//! (manifolds, base categories) through intermediate (morphisms, sheaves)
//! to advanced (adjunctions, operads, topos). Bridge to the education engine.

use crate::compiler::parser::{AtpModule, Declaration};

/// Abstraction level for pedagogical ordering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AbstractionLevel {
    /// Level 0: foundational objects (manifolds, categories).
    Foundational = 0,
    /// Level 1: basic structure (sheaves, presheaves, bundles).
    BasicStructure = 1,
    /// Level 2: arrows/maps (morphisms, operators).
    ArrowMaps = 2,
    /// Level 3: higher structure (functors, natural transformations).
    HigherStructure = 3,
    /// Level 4: advanced (adjunctions, operads, topos, orbits).
    Advanced = 4,
    /// Level 5: infrastructure (networks, deploys, tensors).
    Infrastructure = 5,
}

/// A single entry in the pedagogical ordering.
#[derive(Debug, Clone)]
pub struct PedagogicalEntry {
    /// Name of the declaration.
    pub name: String,
    /// Kind of declaration.
    pub kind: String,
    /// Abstraction level.
    pub level: AbstractionLevel,
}

/// Pedagogical profile of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct PedagogicalProfile {
    /// Ordered list of declarations by pedagogical sequence.
    pub ordering: Vec<PedagogicalEntry>,
    /// Count of declarations per abstraction level.
    pub level_counts: [usize; 6],
    /// Mean abstraction level.
    pub mean_level: f64,
}

/// Determine the abstraction level of a declaration.
fn abstraction_level(decl: &Declaration) -> (AbstractionLevel, String, String) {
    match decl {
        Declaration::Manifold(m) => (
            AbstractionLevel::Foundational,
            m.name.clone(),
            "manifold".into(),
        ),
        Declaration::Category(c) => (
            AbstractionLevel::Foundational,
            c.name.clone(),
            "category".into(),
        ),
        Declaration::Sheaf(s) => (
            AbstractionLevel::BasicStructure,
            s.name.clone(),
            "sheaf".into(),
        ),
        Declaration::Presheaf(p) => (
            AbstractionLevel::BasicStructure,
            p.name.clone(),
            "presheaf".into(),
        ),
        Declaration::Bundle(b) => (
            AbstractionLevel::BasicStructure,
            b.name.clone(),
            "bundle".into(),
        ),
        Declaration::Morphism(m) => (
            AbstractionLevel::ArrowMaps,
            m.name.clone(),
            "morphism".into(),
        ),
        Declaration::Operator(o) => (
            AbstractionLevel::ArrowMaps,
            o.name.clone(),
            "operator".into(),
        ),
        Declaration::Cohomology(ch) => (
            AbstractionLevel::ArrowMaps,
            ch.name.clone(),
            "cohomology".into(),
        ),
        Declaration::Functor(f) => (
            AbstractionLevel::HigherStructure,
            f.name.clone(),
            "functor".into(),
        ),
        Declaration::NaturalTransformation(nt) => (
            AbstractionLevel::HigherStructure,
            nt.name.clone(),
            "natural_transformation".into(),
        ),
        Declaration::Adjunction(a) => (
            AbstractionLevel::Advanced,
            a.name.clone(),
            "adjunction".into(),
        ),
        Declaration::Operad(o) => (AbstractionLevel::Advanced, o.name.clone(), "operad".into()),
        Declaration::Topos(t) => (AbstractionLevel::Advanced, t.name.clone(), "topos".into()),
        Declaration::Orbit(o) => (AbstractionLevel::Advanced, o.name.clone(), "orbit".into()),
        Declaration::Network(n) => (
            AbstractionLevel::Infrastructure,
            n.name.clone(),
            "network".into(),
        ),
        Declaration::Deploy(d) => (
            AbstractionLevel::Infrastructure,
            d.morphism.clone(),
            "deploy".into(),
        ),
        Declaration::Tensor(t) => (
            AbstractionLevel::Infrastructure,
            t.name.clone(),
            "tensor".into(),
        ),
    }
}

/// Rank declarations by pedagogical ordering — foundational objects first,
/// advanced constructs last.
///
/// Corresponds to ENC-6 (chunking, scaffolding, abstraction ladders,
/// analogy, curriculum sequencing).
pub fn rank_pedagogical_order(module: &AtpModule) -> PedagogicalProfile {
    let mut entries: Vec<PedagogicalEntry> = Vec::with_capacity(module.declarations.len());
    let mut level_counts = [0usize; 6];

    module.declarations.iter().for_each(|decl| {
        let (level, name, kind) = abstraction_level(decl);
        level_counts[level as usize] += 1;
        entries.push(PedagogicalEntry { name, kind, level });
    });

    // Sort by abstraction level (stable sort preserves declaration order within levels).
    entries.sort_by_key(|e| e.level);

    let mean_level = if entries.is_empty() {
        0.0
    } else {
        entries.iter().map(|e| e.level as usize as f64).sum::<f64>() / entries.len() as f64
    };

    PedagogicalProfile {
        ordering: entries,
        level_counts,
        mean_level,
    }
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
        let pp = rank_pedagogical_order(&module);
        assert!(pp.ordering.is_empty());
        assert_eq!(pp.mean_level, 0.0);
    }

    #[test]
    fn test_ordering_foundational_first() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            manifold M : Dim(2) where\n  section x : M\n  proof q : bounded\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let pp = rank_pedagogical_order(&module);
        assert_eq!(pp.ordering.len(), 2);
        // Manifold (foundational) should come before morphism (arrow).
        assert_eq!(pp.ordering[0].kind, "manifold");
        assert_eq!(pp.ordering[1].kind, "morphism");
    }

    #[test]
    fn test_mean_level() {
        let src = "manifold M : Dim(1) where\n  section x : M\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let pp = rank_pedagogical_order(&module);
        assert_eq!(pp.mean_level, 0.0); // Foundational = 0
    }
}
