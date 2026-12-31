//! --- yaml
//! title: Russian Natural Language Lambda Search
//! file_name: ru_search.rs
//! status: ACTIVE
//! invariance_level: Tier 11
//! logic_system: Kernel Atlas
//! substrate: Rust
//! lambda: L121
//! engine: Kernel Atlas
//! morphism_type: SEARCH
//! ---
//!
//! # L121 - Russian Natural Language Lambda Search
//!
//! Extension of L121 to support natural language queries in Russian.
//! Maps Russian mathematical terminology to lambda tags.
//!
//! ## Test 41: Russian Lambda Search
//! Query: "Поиск предела сходимости бесконечного ряда"
//! Expected: L001 and L002 as top-ranked results
//!
//! Tower bridges:
//!   down -> l060 (category theory), l108 (genesis)
//!   up   -> l122 (similarity), l141 (theorem template)

use super::lambda_locator::{search_lambdas, LambdaEntry, MatchResult};
use std::collections::HashMap;

/// Russian mathematical term to tower tags mapping
pub struct RuTermMapper {
    /// Maps Russian terms to canonical tower tags
    term_to_tags: HashMap<String, Vec<String>>,
}

impl Default for RuTermMapper {
    fn default() -> Self {
        Self::new()
    }
}

impl RuTermMapper {
    pub fn new() -> Self {
        let mut term_to_tags = HashMap::new();

        // Series and limits terminology
        term_to_tags.insert(
            "предел".to_string(),
            vec!["limit".to_string(), "convergence".to_string()],
        );
        term_to_tags.insert(
            "сходимость".to_string(),
            vec!["convergence".to_string(), "series".to_string()],
        );
        term_to_tags.insert("бесконечный".to_string(), vec!["infinite".to_string()]);
        term_to_tags.insert(
            "ряд".to_string(),
            vec!["series".to_string(), "power_series".to_string()],
        );
        term_to_tags.insert(
            "ряда".to_string(),
            vec!["series".to_string(), "power_series".to_string()],
        );
        term_to_tags.insert("степенной".to_string(), vec!["power_series".to_string()]);
        term_to_tags.insert(
            "радиус".to_string(),
            vec!["radius".to_string(), "convergence".to_string()],
        );

        // Integration terminology
        term_to_tags.insert(
            "интеграл".to_string(),
            vec!["integral".to_string(), "integration".to_string()],
        );
        term_to_tags.insert(
            "интегрирование".to_string(),
            vec!["integration".to_string(), "measure".to_string()],
        );
        term_to_tags.insert(
            "определённый".to_string(),
            vec!["definite_integral".to_string()],
        );
        term_to_tags.insert(
            "неопределённый".to_string(),
            vec!["indefinite_integral".to_string()],
        );

        // Differentiation terminology
        term_to_tags.insert(
            "производная".to_string(),
            vec!["derivative".to_string(), "differentiation".to_string()],
        );
        term_to_tags.insert(
            "дифференцирование".to_string(),
            vec!["differentiation".to_string()],
        );
        term_to_tags.insert(
            "градиент".to_string(),
            vec!["gradient".to_string(), "vector_calculus".to_string()],
        );

        // Linear algebra terminology
        term_to_tags.insert(
            "матрица".to_string(),
            vec!["matrix".to_string(), "linear_algebra".to_string()],
        );
        term_to_tags.insert(
            "вектор".to_string(),
            vec!["vector".to_string(), "linear_algebra".to_string()],
        );
        term_to_tags.insert(
            "собственное".to_string(),
            vec!["eigenvalue".to_string(), "spectral".to_string()],
        );
        term_to_tags.insert("значение".to_string(), vec!["eigenvalue".to_string()]); // context-dependent
        term_to_tags.insert("определитель".to_string(), vec!["determinant".to_string()]);
        term_to_tags.insert("след".to_string(), vec!["trace".to_string()]);

        // PDE terminology
        term_to_tags.insert("уравнение".to_string(), vec!["equation".to_string()]);
        term_to_tags.insert(
            "дифференциальное".to_string(),
            vec!["differential".to_string(), "pde".to_string()],
        );
        term_to_tags.insert(
            "частные".to_string(),
            vec!["partial".to_string(), "pde".to_string()],
        );
        term_to_tags.insert(
            "производные".to_string(),
            vec!["derivative".to_string(), "pde".to_string()],
        );

        // Probability terminology
        term_to_tags.insert(
            "вероятность".to_string(),
            vec!["probability".to_string(), "measure".to_string()],
        );
        term_to_tags.insert(
            "распределение".to_string(),
            vec!["distribution".to_string(), "probability".to_string()],
        );
        term_to_tags.insert(
            "математическое".to_string(),
            vec!["expected_value".to_string()],
        );
        term_to_tags.insert("ожидание".to_string(), vec!["expected_value".to_string()]);

        // Topology terminology
        term_to_tags.insert("топология".to_string(), vec!["topology".to_string()]);
        term_to_tags.insert(
            "открытое".to_string(),
            vec!["open_set".to_string(), "topology".to_string()],
        );
        term_to_tags.insert("множество".to_string(), vec!["set".to_string()]);
        term_to_tags.insert(
            "компактность".to_string(),
            vec!["compact".to_string(), "topology".to_string()],
        );

        // Verbs of motion / dynamics (for Test 42)
        term_to_tags.insert(
            "движение".to_string(),
            vec![
                "motion".to_string(),
                "dynamics".to_string(),
                "pde".to_string(),
            ],
        );
        term_to_tags.insert(
            "поток".to_string(),
            vec!["flow".to_string(), "dynamics".to_string()],
        );
        term_to_tags.insert(
            "эволюция".to_string(),
            vec![
                "evolution".to_string(),
                "dynamics".to_string(),
                "pde".to_string(),
            ],
        );

        Self { term_to_tags }
    }

    /// Extract tags from a Russian natural language query
    pub fn extract_tags(&self, query: &str) -> Vec<String> {
        let mut tags = Vec::new();
        let query_lower = query.to_lowercase();

        // Tokenize by whitespace and punctuation
        {
            let mut __iter = (query_lower
                .split(|c: char| c.is_whitespace() || c == ',' || c == '.'))
            .into_iter();
            loop {
                match __iter.next() {
                    Some(word) => {
                        let word = word.trim();
                        if word.is_empty() {
                            continue;
                        }

                        if let Some(mapped_tags) = self.term_to_tags.get(word) {
                            tags.extend(mapped_tags.iter().cloned());
                        }
                    }
                    None => break,
                }
            }
        }

        // Deduplicate while preserving order
        let mut seen = std::collections::HashSet::new();
        tags.retain(|tag| seen.insert(tag.clone()));

        tags
    }
}

/// Build the standard tower registry for search
pub fn build_tower_registry() -> Vec<LambdaEntry> {
    vec![
        LambdaEntry {
            lambda_id: 1,
            name: "Power Series".to_string(),
            domain_tags: vec![
                "series".to_string(),
                "power_series".to_string(),
                "convergence".to_string(),
            ],
            codomain_tags: vec!["convergence_result".to_string(), "radius".to_string()],
            tier: 1,
        },
        LambdaEntry {
            lambda_id: 2,
            name: "Integral Test".to_string(),
            domain_tags: vec![
                "series".to_string(),
                "integral".to_string(),
                "convergence".to_string(),
            ],
            codomain_tags: vec!["convergence_result".to_string(), "bounds".to_string()],
            tier: 1,
        },
        LambdaEntry {
            lambda_id: 3,
            name: "Comparison".to_string(),
            domain_tags: vec!["series".to_string(), "comparison".to_string()],
            codomain_tags: vec!["convergence_result".to_string()],
            tier: 1,
        },
        LambdaEntry {
            lambda_id: 4,
            name: "Alternating Series".to_string(),
            domain_tags: vec!["series".to_string(), "alternating".to_string()],
            codomain_tags: vec!["convergence_result".to_string(), "error_bound".to_string()],
            tier: 1,
        },
        LambdaEntry {
            lambda_id: 5,
            name: "Differentiation".to_string(),
            domain_tags: vec!["differentiation".to_string(), "derivative".to_string()],
            codomain_tags: vec!["derivative".to_string(), "gradient".to_string()],
            tier: 1,
        },
        LambdaEntry {
            lambda_id: 12,
            name: "PDE".to_string(),
            domain_tags: vec![
                "pde".to_string(),
                "differential".to_string(),
                "evolution".to_string(),
                "dynamics".to_string(),
            ],
            codomain_tags: vec!["solution".to_string(), "flow".to_string()],
            tier: 3,
        },
        LambdaEntry {
            lambda_id: 13,
            name: "Linear Algebra".to_string(),
            domain_tags: vec![
                "linear_algebra".to_string(),
                "matrix".to_string(),
                "vector".to_string(),
            ],
            codomain_tags: vec!["eigenvalue".to_string(), "decomposition".to_string()],
            tier: 3,
        },
        LambdaEntry {
            lambda_id: 15,
            name: "Measure Theory".to_string(),
            domain_tags: vec![
                "measure".to_string(),
                "probability".to_string(),
                "integration".to_string(),
            ],
            codomain_tags: vec!["expectation".to_string(), "measure".to_string()],
            tier: 3,
        },
        LambdaEntry {
            lambda_id: 16,
            name: "Probability".to_string(),
            domain_tags: vec!["probability".to_string(), "distribution".to_string()],
            codomain_tags: vec!["probability".to_string(), "expected_value".to_string()],
            tier: 3,
        },
        LambdaEntry {
            lambda_id: 21,
            name: "Topology".to_string(),
            domain_tags: vec![
                "topology".to_string(),
                "open_set".to_string(),
                "compact".to_string(),
            ],
            codomain_tags: vec!["topological_property".to_string()],
            tier: 3,
        },
    ]
}

/// Search for lambdas using a Russian natural language query
///
/// Returns ranked matches with explanations
pub fn search_ru(query: &str) -> Vec<MatchResult> {
    let mapper = RuTermMapper::new();
    let tags = mapper.extract_tags(query);

    if tags.is_empty() {
        return Vec::new();
    }

    let registry = build_tower_registry();

    // Use extracted tags as both domain and codomain for general search
    search_lambdas(&registry, &tags, &tags)
}

/// Test 41: Search for limit/convergence of infinite series
///
/// Query: "Поиск предела сходимости бесконечного ряда"
/// Expected: L001 (Power Series) and L002 (Integral Test) as top results
pub fn test_41_search_series_convergence() -> (String, Vec<MatchResult>) {
    let query = "Поиск предела сходимости бесконечного ряда";
    let results = search_ru(query);

    let report = format!(
        r#"
═══════════════════════════════════════════════════════════════
            ТЕСТ 41: ПОИСК ЛЯМБДА-ОПЕРАТОРОВ (Kernel Atlas L121)
═══════════════════════════════════════════════════════════════

ЗАПРОС (русский):
  «{}»

ИЗВЛЕЧЁННЫЕ ТЕГИ:
  {:?}

РЕЗУЛЬТАТЫ ПОИСКА:
{}

ОЖИДАЕМЫЕ РЕЗУЛЬТАТЫ: L001 (Power Series), L002 (Integral Test)
СТАТУС: {}
═══════════════════════════════════════════════════════════════
"#,
        query,
        RuTermMapper::new().extract_tags(query),
        results
            .iter()
            .enumerate()
            .map(|(i, r)| format!(
                "  {}. L{:03} {} (score: {:.2})",
                i + 1,
                r.lambda_id,
                r.name,
                r.score
            ))
            .collect::<Vec<_>>()
            .join("\n"),
        if results
            .iter()
            .take(3)
            .any(|r| r.lambda_id == 1 || r.lambda_id == 2)
        {
            "УСПЕШНО - L001/L002 найдены в топ-3"
        } else {
            "ТРЕБУЕТ ПРОВЕРКИ"
        }
    );

    (report, results)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_41_finds_l001_and_l002() {
        let (_report, results) = test_41_search_series_convergence();

        // L001 and L002 should be in the results
        let found_l001 = results.iter().any(|r| r.lambda_id == 1);
        let found_l002 = results.iter().any(|r| r.lambda_id == 2);

        assert!(found_l001, "L001 (Power Series) should be found");
        assert!(found_l002, "L002 (Integral Test) should be found");

        // They should be highly ranked (top 3)
        let top_ids: Vec<u32> = results.iter().take(3).map(|r| r.lambda_id).collect();
        assert!(
            top_ids.contains(&1) || top_ids.contains(&2),
            "L001 or L002 should be in top 3, got: {:?}",
            top_ids
        );
    }

    #[test]
    fn test_ru_term_extraction() {
        let mapper = RuTermMapper::new();

        let tags = mapper.extract_tags("Поиск предела сходимости бесконечного ряда");
        assert!(tags.contains(&"limit".to_string()) || tags.contains(&"convergence".to_string()));
        assert!(tags.contains(&"series".to_string()) || tags.contains(&"power_series".to_string()));
    }

    #[test]
    fn test_pde_search() {
        let query = "дифференциальное уравнение в частных производных эволюция";
        let results = search_ru(query);

        let found_l012 = results.iter().any(|r| r.lambda_id == 12);
        assert!(found_l012, "L012 (PDE) should be found for PDE query");
    }

    #[test]
    fn test_probability_search() {
        let query = "вероятность распределение математическое ожидание";
        let results = search_ru(query);

        let found_prob = results
            .iter()
            .any(|r| r.lambda_id == 15 || r.lambda_id == 16);
        assert!(
            found_prob,
            "L015 or L016 should be found for probability query"
        );
    }
}
