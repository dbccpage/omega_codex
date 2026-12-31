//! ENC-7: Linguistic & Semantic
//!
//! Domain: syntax, semantics, aspect, case, metaphor, cross-domain mapping.
//! Wires to the Russian-language fusion system (Luda's domain).
//!
//! Extracts naming patterns, cross-domain type references, and semantic
//! structure from an ATP module's declarations.

use crate::compiler::parser::{AtpModule, Declaration};
use std::collections::{HashMap, HashSet};

/// Linguistic profile of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct LinguisticProfile {
    /// All declaration names.
    pub declaration_names: Vec<String>,
    /// Names that appear in both source and target of a morphism/operator
    /// (cross-domain references).
    pub cross_domain_types: Vec<String>,
    /// Number of morphisms/operators that bridge different type namespaces.
    pub cross_domain_morphism_count: usize,
    /// Naming pattern counts (e.g., how many names use snake_case vs CamelCase).
    pub snake_case_count: usize,
    pub camel_case_count: usize,
    /// Average declaration name length.
    pub avg_name_length: f64,
    /// Unique type names used across source/target positions.
    pub type_vocabulary_size: usize,
}

/// Check if a name uses snake_case.
fn is_snake_case(name: &str) -> bool {
    name.contains('_') && name == name.to_lowercase()
}

/// Check if a name uses CamelCase (starts uppercase, no underscores).
fn is_camel_case(name: &str) -> bool {
    !name.contains('_') && name.chars().next().is_some_and(|c| c.is_uppercase())
}

/// Analyze the linguistic/semantic structure of an ATP module.
///
/// Corresponds to ENC-7 (syntax, semantics, aspect, case, metaphor,
/// cross-domain mapping). Wires to the Russian-language fusion system.
pub fn analyze_linguistic(module: &AtpModule) -> LinguisticProfile {
    let mut lp = LinguisticProfile::default();
    let mut all_type_names = HashSet::new();
    let mut source_types = HashSet::new();
    let mut target_types = HashSet::new();

    module.declarations.iter().for_each(|decl| {
        let name = match decl {
            Declaration::Manifold(m) => m.name.clone(),
            Declaration::Morphism(m) => {
                source_types.insert(m.source.base_name().to_string());
                target_types.insert(m.target.base_name().to_string());
                all_type_names.insert(m.source.base_name().to_string());
                all_type_names.insert(m.target.base_name().to_string());
                m.name.clone()
            }
            Declaration::Sheaf(s) => s.name.clone(),
            Declaration::Adjunction(a) => {
                all_type_names.insert(a.left.source.base_name().to_string());
                all_type_names.insert(a.left.target.base_name().to_string());
                all_type_names.insert(a.right.source.base_name().to_string());
                all_type_names.insert(a.right.target.base_name().to_string());
                a.name.clone()
            }
            Declaration::Orbit(o) => {
                source_types.insert(o.source.base_name().to_string());
                target_types.insert(o.target.base_name().to_string());
                all_type_names.insert(o.source.base_name().to_string());
                all_type_names.insert(o.target.base_name().to_string());
                o.name.clone()
            }
            Declaration::Functor(f) => {
                all_type_names.insert(f.source_cat.clone());
                all_type_names.insert(f.target_cat.clone());
                f.name.clone()
            }
            Declaration::NaturalTransformation(nt) => nt.name.clone(),
            Declaration::Category(c) => c.name.clone(),
            Declaration::Operator(op) => {
                source_types.insert(op.source.base_name().to_string());
                target_types.insert(op.target.base_name().to_string());
                all_type_names.insert(op.source.base_name().to_string());
                all_type_names.insert(op.target.base_name().to_string());
                op.name.clone()
            }
            Declaration::Tensor(t) => t.name.clone(),
            Declaration::Network(n) => n.name.clone(),
            Declaration::Deploy(d) => d.morphism.clone(),
            Declaration::Operad(o) => o.name.clone(),
            Declaration::Bundle(b) => b.name.clone(),
            Declaration::Topos(t) => t.name.clone(),
            Declaration::Presheaf(p) => p.name.clone(),
            Declaration::Cohomology(ch) => ch.name.clone(),
        };

        if is_snake_case(&name) {
            lp.snake_case_count += 1;
        } else if is_camel_case(&name) {
            lp.camel_case_count += 1;
        }

        lp.declaration_names.push(name);
    });

    // Cross-domain types: appear in both source and target positions.
    lp.cross_domain_types = source_types.intersection(&target_types).cloned().collect();
    lp.cross_domain_types.sort();

    // Count morphisms that bridge different namespaces.
    let mut morphism_cross_count = HashMap::new();
    module.declarations.iter().for_each(|decl| {
        if let Declaration::Morphism(m) = decl {
            if m.source.base_name() != m.target.base_name() {
                *morphism_cross_count
                    .entry(format!("{}→{}", m.source.base_name(), m.target.base_name()))
                    .or_insert(0usize) += 1;
            }
        }
    });
    lp.cross_domain_morphism_count = morphism_cross_count.len();

    lp.type_vocabulary_size = all_type_names.len();
    lp.avg_name_length = if lp.declaration_names.is_empty() {
        0.0
    } else {
        lp.declaration_names.iter().map(|n| n.len()).sum::<usize>() as f64
            / lp.declaration_names.len() as f64
    };

    lp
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
        let lp = analyze_linguistic(&module);
        assert!(lp.declaration_names.is_empty());
        assert_eq!(lp.type_vocabulary_size, 0);
    }

    #[test]
    fn test_cross_domain_detection() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            morphism g : B -> C where\n  g(x) = h(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let lp = analyze_linguistic(&module);
        // B appears in both source (g) and target (f), so it's cross-domain.
        assert!(lp.cross_domain_types.contains(&"B".to_string()));
    }

    #[test]
    fn test_naming_pattern() {
        let src = "manifold MySpace : Dim(2) where\n  section x : MySpace\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let lp = analyze_linguistic(&module);
        assert_eq!(lp.camel_case_count, 1); // MySpace
        assert_eq!(lp.snake_case_count, 0);
    }
}
