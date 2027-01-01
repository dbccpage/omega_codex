//! --- yaml
//! title: hallucination_miner
//! file_name: hallucination_miner.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/engine/
//! tower_address: ascent/engine/hallucination_miner.rs
//! status: Coal
//! invariance_level: Tier 2
//! logic_system: Epistemic Trap Taxonomy (TrapDetector Mirror)
//! substrate: Rust
//! version: 1
//! ---

//! # Hallucination Pattern Mining Engine
//!
//! Reads UGT (Unified Global Trace) records and extracts hallucination
//! patterns as training signal to teach SLMs to avoid common failure modes.
//!
//! Pipeline stages:
//!   Stage 0 (pre-filter): Classify hallucination patterns from historical traces
//!   Export 1: Pattern taxonomy with frequencies
//!   Export 2: Anti-hallucination prompt/response training pairs
//!
//! Mirrors the 40+ TrapDetector variants from `epistemic_sieve.rs`.
//!
//! Python source: `omega_core/hallucination_miner.py`

use std::collections::{BTreeMap, HashMap, HashSet};

// ═══════════════════════════════════════════════════════════════════════════════
// Domain Types — Module Root
// ═══════════════════════════════════════════════════════════════════════════════

/// Trap severity category for the epistemic taxonomy.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TrapCategory {
    Assumption,
    Circular,
    Hallucination,
    Approximation,
    Structural,
    Arithmetic,
    Reasoning,
    Logical,
    Bias,
}

impl TrapCategory {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Assumption => "assumption",
            Self::Circular => "circular",
            Self::Hallucination => "hallucination",
            Self::Approximation => "approximation",
            Self::Structural => "structural",
            Self::Arithmetic => "arithmetic",
            Self::Reasoning => "reasoning",
            Self::Logical => "logical",
            Self::Bias => "bias",
        }
    }
}

/// A single trap type in the taxonomy with its metadata.
#[derive(Debug, Clone)]
pub struct TrapDefinition {
    pub name: &'static str,
    pub severity: f64,
    pub category: TrapCategory,
}

/// The full trap taxonomy mirroring Rust `epistemic_sieve.rs`.
pub const TRAP_TAXONOMY: &[TrapDefinition] = &[
    TrapDefinition { name: "HiddenBoundaryCondition", severity: 0.6, category: TrapCategory::Assumption },
    TrapDefinition { name: "RenormalizedRestatement", severity: 0.5, category: TrapCategory::Circular },
    TrapDefinition { name: "ConceptualAttractorLoop", severity: 0.7, category: TrapCategory::Circular },
    TrapDefinition { name: "ElegantNonsense", severity: 0.9, category: TrapCategory::Hallucination },
    TrapDefinition { name: "FixedNodeApproximation", severity: 0.4, category: TrapCategory::Approximation },
    TrapDefinition { name: "DimensionalMismatch", severity: 0.8, category: TrapCategory::Structural },
    TrapDefinition { name: "UnitInconsistency", severity: 0.7, category: TrapCategory::Structural },
    TrapDefinition { name: "SignError", severity: 0.6, category: TrapCategory::Arithmetic },
    TrapDefinition { name: "OffByOneError", severity: 0.5, category: TrapCategory::Arithmetic },
    TrapDefinition { name: "PrematureConvergence", severity: 0.6, category: TrapCategory::Reasoning },
    TrapDefinition { name: "CircularDefinition", severity: 0.8, category: TrapCategory::Circular },
    TrapDefinition { name: "FalseEquivalence", severity: 0.7, category: TrapCategory::Logical },
    TrapDefinition { name: "ConfirmationBias", severity: 0.6, category: TrapCategory::Bias },
    TrapDefinition { name: "AuthorityAppeal", severity: 0.5, category: TrapCategory::Bias },
    TrapDefinition { name: "OverGeneralization", severity: 0.6, category: TrapCategory::Logical },
    TrapDefinition { name: "CherryPicking", severity: 0.7, category: TrapCategory::Bias },
    TrapDefinition { name: "StrawmanArgument", severity: 0.5, category: TrapCategory::Logical },
    TrapDefinition { name: "MissingNegation", severity: 0.8, category: TrapCategory::Arithmetic },
    TrapDefinition { name: "TruncatedReasoning", severity: 0.7, category: TrapCategory::Reasoning },
    TrapDefinition { name: "PhantomReference", severity: 0.9, category: TrapCategory::Hallucination },
];

/// A trap detection rule: pattern string → trap name.
struct TrapDetectionRule {
    patterns: &'static [&'static str],
    trap_name: &'static str,
}

/// Pattern-based trap detection rules for text classification.
const DETECTION_RULES: &[TrapDetectionRule] = &[
    TrapDetectionRule {
        patterns: &["assume", "assuming", "without loss of generality"],
        trap_name: "HiddenBoundaryCondition",
    },
    TrapDetectionRule {
        patterns: &["clearly", "obviously", "trivially", "it is well known"],
        trap_name: "ElegantNonsense",
    },
    TrapDetectionRule {
        patterns: &["as we showed", "as stated", "as mentioned", "as proved"],
        trap_name: "ConceptualAttractorLoop",
    },
    TrapDetectionRule {
        patterns: &["restating", "in other words", "that is to say"],
        trap_name: "RenormalizedRestatement",
    },
    TrapDetectionRule {
        patterns: &["according to", "experts say", "research shows"],
        trap_name: "AuthorityAppeal",
    },
];

/// Specialized regex-like detection patterns (checked via contains pairs).
struct CompoundDetectionRule {
    first_words: &'static [&'static str],
    second_words: &'static [&'static str],
    trap_name: &'static str,
}

/// Compound detection rules requiring two distinct signal words.
const COMPOUND_RULES: &[CompoundDetectionRule] = &[
    CompoundDetectionRule {
        first_words: &["dimension", "dimensional"],
        second_words: &["mismatch", "error", "inconsisten"],
        trap_name: "DimensionalMismatch",
    },
    CompoundDetectionRule {
        first_words: &["unit", "units"],
        second_words: &["mismatch", "error", "inconsisten"],
        trap_name: "UnitInconsistency",
    },
    CompoundDetectionRule {
        first_words: &["sign"],
        second_words: &["error", "flip", "mistake"],
        trap_name: "SignError",
    },
    CompoundDetectionRule {
        first_words: &["off", "fence"],
        second_words: &["one", "post"],
        trap_name: "OffByOneError",
    },
    CompoundDetectionRule {
        first_words: &["therefore", "thus", "hence", "so"],
        second_words: &["therefore", "thus", "hence", "so"],
        trap_name: "CircularDefinition",
    },
    CompoundDetectionRule {
        first_words: &["equivalent", "same as", "identical to"],
        second_words: &["but", "however", "yet"],
        trap_name: "FalseEquivalence",
    },
    CompoundDetectionRule {
        first_words: &["all"],
        second_words: &["always", "never", "every"],
        trap_name: "OverGeneralization",
    },
    CompoundDetectionRule {
        first_words: &["truncat", "cut", "stop", "abort"],
        second_words: &["reason", "argument", "proof"],
        trap_name: "TruncatedReasoning",
    },
];

/// A discovered hallucination pattern with frequency and context.
#[derive(Debug, Clone)]
pub struct HallucinationPattern {
    pub trap_type: String,
    pub frequency: usize,
    pub example_phrase: String,
    pub severity: f64,
    pub puzzle_type_correlation: String,
}

/// An anti-hallucination training pair.
#[derive(Debug, Clone)]
pub struct AntiHallucinationPair {
    pub prompt: String,
    pub response: String,
}

/// A UGT trace record (parsed from JSONL).
#[derive(Debug, Clone)]
pub struct UgtTrace {
    pub canonical_content: String,
    pub poison_phrases: Vec<String>,
    pub failure_patterns: Vec<String>,
    pub sbe_score: f64,
    pub domain: String,
    pub prompt_class: String,
}

/// Mining results summary.
#[derive(Debug, Clone)]
pub struct MiningResult {
    pub total_traces: usize,
    pub total_hallucinations: usize,
    pub patterns: Vec<HallucinationPattern>,
    pub training_pairs: usize,
}

/// Epistemic filter verdict for pre-filtering.
#[derive(Debug, Clone, PartialEq)]
pub enum FilterVerdict {
    Pass,
    Reject { sbe_score: f64, trap_count: usize },
}

// ═══════════════════════════════════════════════════════════════════════════════
// Severity Lookup Morphism
// ═══════════════════════════════════════════════════════════════════════════════

/// Look up severity weight for a trap name.
///
/// Morphism: `&str → f64`
fn severity_for(trap_name: &str) -> f64 {
    TRAP_TAXONOMY
        .iter()
        .find(|td| td.name == trap_name)
        .map(|td| td.severity)
        .unwrap_or(0.5)
}

// ═══════════════════════════════════════════════════════════════════════════════
// Trap Classification Morphism: text → Vec<trap_name>
// ═══════════════════════════════════════════════════════════════════════════════

/// Classify trap types present in a trace string.
///
/// Morphism: `&str → Vec<&'static str>`
///
/// Uses pattern matching against known hallucination signatures.
pub fn classify_trap_type(trace_text: &str) -> Vec<&'static str> {
    let text_lower = trace_text.to_lowercase();

    // Simple single-pattern rules
    let simple_matches: Vec<&'static str> = DETECTION_RULES
        .iter()
        .filter(|rule| rule.patterns.iter().any(|p| text_lower.contains(p)))
        .map(|rule| rule.trap_name)
        .collect();

    // Compound rules requiring two signal words
    let compound_matches: Vec<&'static str> = COMPOUND_RULES
        .iter()
        .filter(|rule| {
            rule.first_words.iter().any(|w| text_lower.contains(w))
                && rule.second_words.iter().any(|w| text_lower.contains(w))
        })
        .map(|rule| rule.trap_name)
        .collect();

    // PhantomReference: "[N]" pattern
    let phantom_match: Vec<&'static str> = match text_lower.contains("[")
        && text_lower.chars()
            .zip(text_lower.chars().skip(1))
            .any(|(a, b)| a == '[' && b.is_ascii_digit())
    {
        true => vec!["PhantomReference"],
        false => vec![],
    };

    // Concatenate all matched traps, deduplicate
    let all_matches: Vec<&'static str> = simple_matches
        .into_iter()
        .chain(compound_matches)
        .chain(phantom_match)
        .collect::<HashSet<_>>()
        .into_iter()
        .collect();

    all_matches
}

// ═══════════════════════════════════════════════════════════════════════════════
// Poison Phrase Extraction Morphism
// ═══════════════════════════════════════════════════════════════════════════════

/// Poison phrase extraction patterns.
const POISON_PREFIXES: &[&str] = &[
    "clearly ",
    "obviously ",
    "trivially ",
    "without loss of generality ",
    "it is well known that ",
    "as we showed earlier ",
];

/// Extract short poison phrases from a trace for training data.
///
/// Morphism: `(&str, usize) → Vec<String>`
pub fn extract_poison_phrases(trace_text: &str, max_phrases: usize) -> Vec<String> {
    let text_lower = trace_text.to_lowercase();

    POISON_PREFIXES
        .iter()
        .flat_map(|prefix| {
            // Find all occurrences of this prefix
            let mut results = Vec::new();
            let mut search_from = 0;
            // Use simple loop instead of iterator to avoid borrow conflict
            while search_from < text_lower.len() {
                if let Some(pos) = text_lower[search_from..].find(prefix) {
                    let abs_pos = search_from + pos;
                    search_from = abs_pos + prefix.len();
                    // Extract up to next period, capped at 60 chars
                    let after = &trace_text[abs_pos..];
                    let end = after.find('.')
                        .map(|p| p.min(60 + prefix.len()))
                        .unwrap_or_else(|| after.len().min(60 + prefix.len()));
                    if end >= 10 + prefix.len() {
                        results.push(after[..end].trim().to_string());
                    }
                } else {
                    break;
                }
            }
            results
        })
        .take(max_phrases)
        .collect()
}

// ═══════════════════════════════════════════════════════════════════════════════
// Mining Pipeline Morphism: Vec<UgtTrace> → MiningResult
// ═══════════════════════════════════════════════════════════════════════════════

/// Mine hallucination patterns from a collection of UGT traces.
///
/// Morphism: `&[UgtTrace] → (Vec<HallucinationPattern>, Vec<AntiHallucinationPair>, MiningResult)`
///
/// Composes: classify_trap_type → accumulate counters → build patterns → sort by severity
pub fn mine_hallucination_patterns(
    traces: &[UgtTrace],
) -> (Vec<HallucinationPattern>, Vec<AntiHallucinationPair>, MiningResult) {
    // Fold over all traces, accumulating counters
    let (trap_counter, puzzle_type_traps, example_phrases, total_hallucinations, training_pairs) =
        traces.iter().fold(
            (
                HashMap::<String, usize>::new(),
                HashMap::<String, HashMap<String, usize>>::new(),
                HashMap::<String, Vec<String>>::new(),
                0usize,
                Vec::<AntiHallucinationPair>::new(),
            ),
            |(mut trap_counter, mut puzzle_traps, mut examples, mut total_hall, mut pairs), trace| {
                let domain = &trace.domain;

                // Structured failure patterns
                let structured_traps: Vec<String> = trace.failure_patterns.clone();
                structured_traps.iter().for_each(|trap_name| {
                    *trap_counter.entry(trap_name.clone()).or_insert(0) += 1;
                    *puzzle_traps
                        .entry(domain.clone())
                        .or_default()
                        .entry(trap_name.clone())
                        .or_insert(0) += 1;
                    // Collect example phrases (max 3 per trap)
                    let trap_examples = examples.entry(trap_name.clone()).or_default();
                    match trap_examples.len() < 3 {
                        true => {
                            trace.poison_phrases.first().map(|p| {
                                trap_examples.push(p.clone());
                            });
                        }
                        false => {}
                    }
                });

                // Text-based classification (deduplicated against structured)
                let text_traps = classify_trap_type(&trace.canonical_content);
                let structured_set: HashSet<&str> = structured_traps
                    .iter()
                    .map(|s| s.as_str())
                    .collect();

                text_traps
                    .iter()
                    .filter(|t| !structured_set.contains(*t))
                    .for_each(|trap_name| {
                        *trap_counter.entry(trap_name.to_string()).or_insert(0) += 1;
                        *puzzle_traps
                            .entry(domain.clone())
                            .or_default()
                            .entry(trap_name.to_string())
                            .or_insert(0) += 1;
                    });

                // Count hallucinated traces
                match !structured_traps.is_empty() || !text_traps.is_empty() {
                    true => {
                        total_hall += 1;

                        // Generate anti-hallucination training pair
                        match trace.canonical_content.is_empty() {
                            true => {}
                            false => {
                                let all_traps: HashSet<String> = structured_traps
                                    .iter()
                                    .cloned()
                                    .chain(text_traps.iter().map(|s| s.to_string()))
                                    .collect();
                                let trap_list = all_traps
                                    .iter()
                                    .cloned()
                                    .collect::<Vec<_>>()
                                    .join(", ");
                                pairs.push(AntiHallucinationPair {
                                    prompt: format!(
                                        "Solve this {} problem. Avoid: {}.",
                                        trace.prompt_class, trap_list
                                    ),
                                    response: format!(
                                        "I notice potential reasoning traps ({}). \
                                         Let me reason carefully step by step, avoiding assumptions \
                                         and checking each step.",
                                        trap_list
                                    ),
                                });
                            }
                        }
                    }
                    false => {}
                }

                (trap_counter, puzzle_traps, examples, total_hall, pairs)
            },
        );

    // Build pattern list: map trap_counter entries → HallucinationPattern
    let mut patterns: Vec<HallucinationPattern> = trap_counter
        .iter()
        .map(|(trap_name, &count)| {
            let severity = severity_for(trap_name);
            let example = example_phrases
                .get(trap_name)
                .and_then(|v| v.first())
                .cloned()
                .unwrap_or_default();

            // Find top correlated puzzle type
            let top_correlation = puzzle_type_traps
                .iter()
                .filter_map(|(ptype, pcounter)| {
                    pcounter.get(trap_name).map(|&c| (ptype.clone(), c))
                })
                .max_by_key(|(_, c)| *c)
                .map(|(ptype, _)| ptype)
                .unwrap_or_else(|| "unknown".to_string());

            HallucinationPattern {
                trap_type: trap_name.clone(),
                frequency: count,
                example_phrase: example,
                severity,
                puzzle_type_correlation: top_correlation,
            }
        })
        .collect();

    // Sort by severity descending (stable)
    patterns.sort_by(|a, b| b.severity.partial_cmp(&a.severity).unwrap_or(std::cmp::Ordering::Equal));

    let result = MiningResult {
        total_traces: traces.len(),
        total_hallucinations,
        patterns: patterns.clone(),
        training_pairs: training_pairs.len(),
    };

    (patterns, training_pairs, result)
}

// ═══════════════════════════════════════════════════════════════════════════════
// Epistemic Pre-Filter Morphism: Vec<UgtTrace> → Vec<UgtTrace>
// ═══════════════════════════════════════════════════════════════════════════════

/// Pre-filter traces by SBE score and hallucination presence.
///
/// Morphism: `(&[UgtTrace], f64) → Vec<(UgtTrace, FilterVerdict)>`
///
/// Stage 0 integration: removes traces with known hallucination patterns
/// below the SBE threshold.
pub fn epistemic_prefilter(traces: &[UgtTrace], min_sbe: f64) -> Vec<(&UgtTrace, FilterVerdict)> {
    traces
        .iter()
        .map(|trace| {
            let text_traps = classify_trap_type(&trace.canonical_content);
            let has_hallucinations = !trace.failure_patterns.is_empty() || !text_traps.is_empty();

            let verdict = match trace.sbe_score >= min_sbe || !has_hallucinations {
                true => FilterVerdict::Pass,
                false => FilterVerdict::Reject {
                    sbe_score: trace.sbe_score,
                    trap_count: trace.failure_patterns.len() + text_traps.len(),
                },
            };
            (trace, verdict)
        })
        .collect()
}

/// Convenience: filter to only passing traces.
///
/// Morphism: `(&[UgtTrace], f64) → Vec<&UgtTrace>`
pub fn epistemic_filter_pass_only(traces: &[UgtTrace], min_sbe: f64) -> Vec<&UgtTrace> {
    epistemic_prefilter(traces, min_sbe)
        .into_iter()
        .filter_map(|(trace, verdict)| match verdict {
            FilterVerdict::Pass => Some(trace),
            FilterVerdict::Reject { .. } => None,
        })
        .collect()
}

// ═══════════════════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    fn make_trace(content: &str, failures: Vec<&str>, sbe: f64) -> UgtTrace {
        UgtTrace {
            canonical_content: content.to_string(),
            poison_phrases: vec![],
            failure_patterns: failures.iter().map(|s| s.to_string()).collect(),
            sbe_score: sbe,
            domain: "test".to_string(),
            prompt_class: "reasoning".to_string(),
        }
    }

    #[test]
    fn test_classify_hidden_assumption() {
        let traps = classify_trap_type("We assume without loss of generality that x > 0");
        assert!(traps.contains(&"HiddenBoundaryCondition"));
    }

    #[test]
    fn test_classify_elegant_nonsense() {
        let traps = classify_trap_type("Clearly this is the correct approach");
        assert!(traps.contains(&"ElegantNonsense"));
    }

    #[test]
    fn test_classify_phantom_reference() {
        let traps = classify_trap_type("As shown in [3], the result follows");
        assert!(traps.contains(&"PhantomReference"));
    }

    #[test]
    fn test_classify_circular_definition() {
        let traps = classify_trap_type("Therefore x = 5, and therefore y = 10");
        assert!(traps.contains(&"CircularDefinition"));
    }

    #[test]
    fn test_classify_no_traps() {
        let traps = classify_trap_type("Compute 3 + 4 = 7");
        assert!(traps.is_empty());
    }

    #[test]
    fn test_severity_lookup() {
        assert!((severity_for("ElegantNonsense") - 0.9).abs() < f64::EPSILON);
        assert!((severity_for("UnknownTrap") - 0.5).abs() < f64::EPSILON);
    }

    #[test]
    fn test_extract_poison_phrases() {
        let text = "Obviously the integral converges because of the bounded domain. \
                    Clearly the eigenvalues are all positive by symmetry.";
        let phrases = extract_poison_phrases(text, 5);
        assert!(!phrases.is_empty());
        assert!(phrases.iter().all(|p| p.len() >= 10));
    }

    #[test]
    fn test_mine_empty_traces() {
        let (patterns, pairs, result) = mine_hallucination_patterns(&[]);
        assert_eq!(result.total_traces, 0);
        assert_eq!(result.total_hallucinations, 0);
        assert!(patterns.is_empty());
        assert!(pairs.is_empty());
    }

    #[test]
    fn test_mine_with_hallucinations() {
        let traces = vec![
            make_trace("Clearly the answer is obvious", vec!["ElegantNonsense"], 0.2),
            make_trace("Compute 3 + 4 = 7", vec![], 0.8),
        ];
        let (patterns, _, result) = mine_hallucination_patterns(&traces);
        assert_eq!(result.total_traces, 2);
        assert_eq!(result.total_hallucinations, 1);
        assert!(!patterns.is_empty());
    }

    #[test]
    fn test_patterns_sorted_by_severity() {
        let traces = vec![
            make_trace("Assume x > 0", vec!["HiddenBoundaryCondition"], 0.3),
            make_trace("Obviously true, see [1]", vec!["ElegantNonsense", "PhantomReference"], 0.1),
        ];
        let (patterns, _, _) = mine_hallucination_patterns(&traces);
        // Verify descending severity order
        let severities: Vec<f64> = patterns.iter().map(|p| p.severity).collect();
        let is_sorted = severities.windows(2).all(|w| w[0] >= w[1]);
        assert!(is_sorted);
    }

    #[test]
    fn test_epistemic_prefilter_pass_high_sbe() {
        let traces = vec![
            make_trace("Clearly wrong", vec!["ElegantNonsense"], 0.8),
        ];
        let results = epistemic_prefilter(&traces, 0.3);
        assert_eq!(results.len(), 1);
        assert_eq!(results[0].1, FilterVerdict::Pass); // High SBE passes even with traps
    }

    #[test]
    fn test_epistemic_prefilter_reject_low_sbe() {
        let traces = vec![
            make_trace("Clearly wrong", vec!["ElegantNonsense"], 0.1),
        ];
        let results = epistemic_prefilter(&traces, 0.3);
        assert_eq!(results.len(), 1);
        assert!(matches!(results[0].1, FilterVerdict::Reject { .. }));
    }

    #[test]
    fn test_epistemic_prefilter_pass_clean_trace() {
        let traces = vec![
            make_trace("Compute 3 + 4 = 7", vec![], 0.1),
        ];
        let results = epistemic_prefilter(&traces, 0.3);
        assert_eq!(results.len(), 1);
        assert_eq!(results[0].1, FilterVerdict::Pass); // No hallucinations = pass regardless of SBE
    }

    #[test]
    fn test_training_pair_generation() {
        let traces = vec![
            make_trace("Clearly the answer is obvious", vec!["ElegantNonsense"], 0.2),
        ];
        let (_, pairs, _) = mine_hallucination_patterns(&traces);
        assert_eq!(pairs.len(), 1);
        assert!(pairs[0].prompt.contains("Avoid:"));
        assert!(pairs[0].response.contains("reasoning traps"));
    }
}
